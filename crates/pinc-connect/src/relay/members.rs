//! The quota of each member and what it relayed, per carrier session and per UDP session.
//!
//! A member's carrier session is charged against its own [`Quota`]: the one the host gave when the carrier opened
//! ([`Relay::carrier_opened_with`]), or the relay-wide [`Config::quota`](super::Config::quota) for
//! [`Relay::carrier_opened`]. So is the member's validated UDP session once the host registers it with its quota
//! ([`Relay::udp_opened`]): every packet the member uploads through the hub tunnel (an SPU datagram) is charged its
//! length, with the same window rule, and one over the quota is dropped and traced as for a carrier
//! ([`Reject::Quota`], [`Trace::QuotaExceeded`](super::Trace::QuotaExceeded), [`Stats::quota_drops`](super::Stats)).
//! A UDP session the host never registered (known only from a stamp) is not charged, as before. The two sessions of a
//! member are metered apart, each against the member's quota, as each carrier session already starts its own window.
//!
//! The host may change a member's quota while a session is open ([`Relay::set_quota`]); the new quota applies from the
//! session's next window, never inside the window that is running: its byte limit and window length from the first
//! charged packet after the running window ended, and for a carrier its session time limit from the first sweep after
//! it ended. So a lowered quota does not refuse bytes the member was already allowed in the window, and a raised one
//! does not reopen a window that refused them. The session time limit applies to carriers only: a UDP session is the
//! hub endpoint's, which the relay neither opens nor closes (it ends with [`Relay::udp_gone`]).
//!
//! The counters of a member ([`Usage`]) live in its session's slot of the session table or of the UDP table, so they
//! take no table of their own and are bounded by those (`C` sessions each): a full table refuses a new session and
//! evicts no member's counters. They belong to the session: a close, a session expiry, a newer carrier of the node
//! (which replaces the older) or the end of the UDP session ([`Relay::udp_gone`]) start them again from zero, as they
//! start the byte window again. A host that wants a member's use across sessions reads [`Relay::usage`] or
//! [`Relay::members`] and adds it up itself.

use pinc_crypto::NodeId;

use super::{Quota, Reject, Relay, Sink};

/// Which session of a member a [`Usage`] belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Via {
    /// Its carrier session.
    Carrier,
    /// Its validated UDP session to the hub, registered with [`Relay::udp_opened`].
    Tunnel,
}

/// What one session of a member relayed, and the quota it is charged against.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Usage {
    /// When the session opened (or was registered): the counters count from then.
    pub since: u64,
    /// The quota of the window that is running.
    pub quota: Quota,
    /// The quota from the session's next window: [`Usage::quota`] unless the host changed it ([`Relay::set_quota`]).
    pub next: Quota,
    /// When the running window started. A window older than [`Quota::window_ns`] ends at the next charged packet.
    pub window_start: u64,
    /// The bytes charged in the window that started at [`Usage::window_start`] (never above its quota's bytes).
    pub window_bytes: u64,
    /// The bytes charged since [`Usage::since`], over every window.
    pub total_bytes: u64,
    /// The packets refused for the byte limit since [`Usage::since`] (each also counts in
    /// [`Stats::quota_drops`](super::Stats::quota_drops)).
    pub refused: u64,
}

impl Usage {
    pub(crate) const fn new(now: u64, quota: Quota) -> Self {
        Self {
            since: now,
            quota,
            next: quota,
            window_start: now,
            window_bytes: 0,
            total_bytes: 0,
            refused: 0,
        }
    }

    /// The quota in force at `now`: the next one once the running window has ended.
    pub(crate) const fn quota_at(&self, now: u64) -> Quota {
        if now.saturating_sub(self.window_start) >= self.quota.window_ns {
            self.next
        } else {
            self.quota
        }
    }

    /// Charge `bytes` at `now`: a window that has ended starts again with the next quota; whether the bytes fit the
    /// window's quota (they are counted) or not (the refusal is counted).
    pub(crate) const fn charge(&mut self, now: u64, bytes: u64) -> bool {
        if now.saturating_sub(self.window_start) >= self.quota.window_ns {
            self.window_start = now;
            self.window_bytes = 0;
            self.quota = self.next;
        }
        let next = self.window_bytes.saturating_add(bytes);
        if next > self.quota.bytes {
            self.refused += 1;
            return false;
        }
        self.window_bytes = next;
        self.total_bytes = self.total_bytes.saturating_add(bytes);
        true
    }
}

/// A member's validated UDP session: when it was last heard, and its meter once the host registered it.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Tunnel {
    pub(crate) heard: Option<u64>,
    pub(crate) meter: Option<Usage>,
}

impl<const C: usize, const R: usize, const MN: usize, const MB: usize> Relay<C, R, MN, MB> {
    /// The host's hub endpoint established a session with `node` (before or after its address validated): charge every
    /// packet it uploads through the tunnel against `quota`, from a new window and new counters. A UDP session already
    /// known keeps its time heard; one already registered (the member opened another session) keeps its window and
    /// counters and takes `quota` from its next window, as [`Relay::set_quota`], so a second session starts no window.
    ///
    /// # Errors
    /// [`Reject::SessionsFull`] if the UDP table has no room for a new member; it is traced and counted once.
    pub fn udp_opened<S: Sink>(&mut self, now: u64, node: &NodeId, quota: Quota, sink: &mut S) -> Result<(), Reject> {
        let meter = Some(Usage::new(now, quota));
        if let Some(t) = self.udp.get_mut(node) {
            match t.meter.as_mut() {
                Some(m) => m.next = quota,
                None => t.meter = meter,
            }
            return Ok(());
        }
        if self.udp.insert(*node, Tunnel { heard: None, meter }).is_err() {
            return Err(self.reject(sink, Reject::SessionsFull, Some(*node)));
        }
        Ok(())
    }

    /// Charge a packet of `bytes` that `node` uploads through the tunnel, if its UDP session is registered.
    pub(crate) fn charge_tunnel<S: Sink>(
        &mut self,
        now: u64,
        node: &NodeId,
        bytes: usize,
        sink: &mut S,
    ) -> Result<(), Reject> {
        let fits = self
            .udp
            .get_mut(node)
            .and_then(|t| t.meter.as_mut())
            .is_none_or(|m| m.charge(now, bytes as u64));
        if fits {
            Ok(())
        } else {
            Err(self.quota_refused(node, sink))
        }
    }

    /// Count and trace a packet of `node` refused for the byte limit.
    pub(crate) fn quota_refused<S: Sink>(&mut self, node: &NodeId, sink: &mut S) -> Reject {
        self.stats.quota_drops += 1;
        sink.emit(super::Effect::Trace(super::Trace::QuotaExceeded { node: *node }));
        Reject::Quota
    }

    /// Charge `node`'s open sessions (its carrier and its registered UDP session) against `quota` from their next
    /// window (see the [module](self)). Returns false, and changes nothing, if the node has neither.
    pub fn set_quota(&mut self, node: &NodeId, quota: Quota) -> bool {
        let mut any = false;
        if let Some(c) = self.clients.get_mut(node) {
            c.meter.next = quota;
            any = true;
        }
        if let Some(m) = self.udp.get_mut(node).and_then(|t| t.meter.as_mut()) {
            m.next = quota;
            any = true;
        }
        any
    }

    /// The counters and quota of `node`'s session `via`, if it has one (a UDP session only once registered).
    pub fn usage(&self, node: &NodeId, via: Via) -> Option<Usage> {
        match via {
            Via::Carrier => self.clients.get(node).map(|c| c.meter),
            Via::Tunnel => self.udp.get(node).and_then(|t| t.meter),
        }
    }

    /// Every open session of a member with its counters and quota: the carriers in the session table's order, then
    /// the registered UDP sessions in the UDP table's order.
    pub fn members(&self) -> impl Iterator<Item = (&NodeId, Via, Usage)> {
        let carriers = self.clients.iter().map(|(n, c)| (n, Via::Carrier, c.meter));
        let tunnels = self
            .udp
            .iter()
            .filter_map(|(n, t)| t.meter.map(|m| (n, Via::Tunnel, m)));
        carriers.chain(tunnels)
    }
}

#[cfg(test)]
#[allow(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::many_single_char_names,
    reason = "tests assert"
)]
mod tests {
    use pinc_crypto::IdentityAlg;

    use super::*;
    use crate::carrier::frame::Frame;
    use crate::relay::datagram::Datagram;
    use crate::relay::{Config, Effect, Reject, SessionId, Sink, Trace};

    const SEC: u64 = 1_000_000_000;

    /// Counts the quota refusals the relay traces.
    #[derive(Default)]
    struct Traced {
        quota: u64,
        expired: u64,
    }

    impl Sink for Traced {
        fn emit(&mut self, e: Effect<'_>) {
            match e {
                Effect::Trace(Trace::QuotaExceeded { .. }) => self.quota += 1,
                Effect::Trace(Trace::SessionExpired { .. }) => self.expired += 1,
                _ => {}
            }
        }
    }

    fn node(tag: u8) -> NodeId {
        NodeId {
            alg: IdentityAlg::Ed25519,
            bytes: [tag; 32],
        }
    }

    /// The relay-wide quota of the tests: 100 bytes per 10 s window, sessions of an hour.
    const BASE: Quota = Quota {
        bytes: 100,
        window_ns: 10 * SEC,
        session_ns: 3600 * SEC,
    };

    fn relay() -> Relay<2, 2, 2, 64> {
        let mut cfg = Config::new(node(99), 7);
        cfg.quota = BASE;
        Relay::new(cfg)
    }

    /// A frame of `n` bytes from `from`: a packet for the relay itself, charged its length.
    fn send(r: &mut Relay<2, 2, 2, 64>, s: &mut Traced, now: u64, from: u8, sid: SessionId, n: usize) -> bool {
        let packet = [0u8; 256];
        let frame = Frame::SelfSend { packet: &packet[..n] };
        match r.carrier_frame(now, &node(from), sid, &frame, s) {
            Ok(()) => true,
            Err(Reject::Quota) => false,
            Err(e) => panic!("{e:?}"),
        }
    }

    #[test]
    fn a_member_with_a_larger_quota_passes_where_the_relay_wide_quota_refuses() {
        let mut r = relay();
        let mut s = Traced::default();
        let big = Quota { bytes: 250, ..BASE };
        let plain = r.carrier_opened(0, node(1), &mut s).unwrap();
        let trusted = r.carrier_opened_with(0, node(2), big, &mut s).unwrap();
        assert!(send(&mut r, &mut s, SEC, 1, plain, 100));
        assert!(
            !send(&mut r, &mut s, SEC, 1, plain, 100),
            "the relay-wide quota let 200 bytes through"
        );
        assert!(send(&mut r, &mut s, SEC, 2, trusted, 100));
        assert!(
            send(&mut r, &mut s, SEC, 2, trusted, 100),
            "the larger quota refused 200 bytes"
        );
        assert!(
            !send(&mut r, &mut s, SEC, 2, trusted, 100),
            "the larger quota let 300 bytes through"
        );
        assert_eq!(r.usage(&node(2), Via::Carrier).unwrap().quota, big);
        assert_eq!(r.usage(&node(1), Via::Carrier).unwrap().quota, BASE);
    }

    #[test]
    fn a_member_with_a_smaller_quota_is_refused_before_the_relay_wide_quota() {
        let mut r = relay();
        let mut s = Traced::default();
        let small = Quota { bytes: 40, ..BASE };
        let sid = r.carrier_opened_with(0, node(1), small, &mut s).unwrap();
        assert!(send(&mut r, &mut s, SEC, 1, sid, 40));
        assert!(
            !send(&mut r, &mut s, SEC, 1, sid, 1),
            "the smaller quota let 41 bytes through"
        );
        assert_eq!(s.quota, 1);
        assert_eq!(r.stats().quota_drops, 1);
    }

    #[test]
    fn the_counters_count_each_members_bytes_and_refusals_and_the_total_survives_the_window() {
        let mut r = relay();
        let mut s = Traced::default();
        let a = r.carrier_opened(0, node(1), &mut s).unwrap();
        let b = r.carrier_opened(0, node(2), &mut s).unwrap();
        assert!(send(&mut r, &mut s, SEC, 1, a, 60));
        assert!(!send(&mut r, &mut s, SEC, 1, a, 60));
        assert!(!send(&mut r, &mut s, 2 * SEC, 1, a, 41));
        assert!(send(&mut r, &mut s, 2 * SEC, 2, b, 10));
        let ua = r.usage(&node(1), Via::Carrier).unwrap();
        assert_eq!((ua.window_bytes, ua.total_bytes, ua.refused, ua.since), (60, 60, 2, 0));
        let ub = r.usage(&node(2), Via::Carrier).unwrap();
        assert_eq!((ub.window_bytes, ub.total_bytes, ub.refused, ub.since), (10, 10, 0, 0));
        // the next window: the window starts again, the total and the refusals stay
        assert!(send(&mut r, &mut s, 11 * SEC, 1, a, 70));
        let ua = r.usage(&node(1), Via::Carrier).unwrap();
        assert_eq!(
            (ua.window_start, ua.window_bytes, ua.total_bytes, ua.refused),
            (11 * SEC, 70, 130, 2)
        );
        assert_eq!(r.stats().quota_drops, 2);
        let mut seen = [(node(0), 0); 2];
        for (slot, (n, _, u)) in seen.iter_mut().zip(r.members()) {
            *slot = (*n, u.total_bytes);
        }
        seen.sort_by_key(|(n, _)| n.bytes);
        assert_eq!(seen, [(node(1), 130), (node(2), 10)]);
        assert_eq!(r.members().count(), 2);
    }

    #[test]
    fn a_new_quota_applies_from_the_next_window_not_inside_the_running_one() {
        let mut r = relay();
        let mut s = Traced::default();
        let sid = r.carrier_opened(0, node(1), &mut s).unwrap();
        assert!(send(&mut r, &mut s, SEC, 1, sid, 80));
        let small = Quota { bytes: 50, ..BASE };
        assert!(r.set_quota(&node(1), small));
        // still the running window of 100 bytes: 20 more pass, and the window keeps its 80
        assert!(
            send(&mut r, &mut s, 2 * SEC, 1, sid, 20),
            "the new quota cut into the running window"
        );
        let u = r.usage(&node(1), Via::Carrier).unwrap();
        assert_eq!((u.quota, u.next), (BASE, small));
        // the next window is charged against the new quota
        assert!(!send(&mut r, &mut s, 10 * SEC, 1, sid, 51));
        assert!(send(&mut r, &mut s, 10 * SEC, 1, sid, 50));
        let u = r.usage(&node(1), Via::Carrier).unwrap();
        assert_eq!((u.quota, u.window_start, u.window_bytes), (small, 10 * SEC, 50));
        assert!(!r.set_quota(&node(2), small), "a node with no carrier took a quota");
    }

    #[test]
    fn each_session_is_closed_at_its_own_time_limit() {
        let mut r = relay();
        let mut s = Traced::default();
        let short = Quota {
            session_ns: 5 * SEC,
            ..BASE
        };
        r.carrier_opened_with(0, node(1), short, &mut s).unwrap();
        r.carrier_opened(0, node(2), &mut s).unwrap();
        r.handle_timeout(5 * SEC, &mut s);
        assert_eq!(s.expired, 1);
        assert!(
            r.usage(&node(1), Via::Carrier).is_none(),
            "the short session outlived its limit"
        );
        assert!(
            r.usage(&node(2), Via::Carrier).is_some(),
            "the relay-wide limit closed the other session"
        );
    }

    #[test]
    fn a_session_limit_set_while_open_applies_at_the_first_sweep_after_the_window() {
        let mut r = relay();
        let mut s = Traced::default();
        r.carrier_opened(0, node(1), &mut s).unwrap();
        let short = Quota {
            session_ns: 5 * SEC,
            ..BASE
        };
        assert!(r.set_quota(&node(1), short));
        r.handle_timeout(6 * SEC, &mut s);
        assert_eq!(s.expired, 0, "the new limit applied inside the running window");
        r.handle_timeout(10 * SEC, &mut s);
        assert_eq!(s.expired, 1, "the new limit did not apply after the window");
    }

    #[test]
    fn the_counters_are_bounded_by_the_session_table_and_start_again_with_each_session() {
        let mut r = relay();
        let mut s = Traced::default();
        let a = r.carrier_opened(0, node(1), &mut s).unwrap();
        r.carrier_opened(0, node(2), &mut s).unwrap();
        assert!(send(&mut r, &mut s, SEC, 1, a, 30));
        // a full table refuses the third member and keeps the counters of the other two
        assert_eq!(r.carrier_opened(SEC, node(3), &mut s), Err(Reject::SessionsFull));
        assert!(r.usage(&node(3), Via::Carrier).is_none());
        assert_eq!(r.members().count(), 2);
        assert_eq!(r.usage(&node(1), Via::Carrier).unwrap().total_bytes, 30);
        // a close frees the slot and its counters; the third member then starts from zero
        r.carrier_closed(2 * SEC, &node(1), a, &mut s);
        assert!(r.usage(&node(1), Via::Carrier).is_none());
        let c = r.carrier_opened(2 * SEC, node(3), &mut s).unwrap();
        assert_eq!(r.usage(&node(3), Via::Carrier).unwrap().total_bytes, 0);
        // a newer carrier of a node starts its counters again
        assert!(send(&mut r, &mut s, 3 * SEC, 3, c, 30));
        r.carrier_opened(4 * SEC, node(3), &mut s).unwrap();
        let u = r.usage(&node(3), Via::Carrier).unwrap();
        assert_eq!((u.since, u.total_bytes, u.window_bytes), (4 * SEC, 0, 0));
    }

    /// An SPU datagram of `n` bytes that `from` uploads through its UDP session to a node the relay does not know.
    fn upload(r: &mut Relay<2, 2, 2, 64>, s: &mut Traced, now: u64, from: u8, n: usize) -> bool {
        let packet = [0u8; 256];
        let d = Datagram::Spu {
            dst: node(50),
            flag: 0,
            packet: &packet[..n],
        };
        let mut buf = [0u8; 512];
        let len = d.encode(&mut buf).unwrap();
        let src = "192.0.2.1:9".parse().unwrap();
        !matches!(
            r.datagram(now, src, Some(&node(from)), &buf[..len], s),
            Err(Reject::Quota)
        )
    }

    #[test]
    fn a_registered_udp_session_is_charged_against_its_members_quota() {
        let mut r = relay();
        let mut s = Traced::default();
        let big = Quota { bytes: 250, ..BASE };
        let small = Quota { bytes: 40, ..BASE };
        r.udp_opened(0, &node(1), BASE, &mut s).unwrap();
        r.udp_opened(0, &node(2), big, &mut s).unwrap();
        assert!(upload(&mut r, &mut s, SEC, 1, 100));
        assert!(
            !upload(&mut r, &mut s, SEC, 1, 1),
            "the tunnel let 101 bytes through the relay-wide quota"
        );
        assert!(upload(&mut r, &mut s, SEC, 2, 100));
        assert!(
            upload(&mut r, &mut s, SEC, 2, 100),
            "the larger quota refused 200 tunnel bytes"
        );
        assert!(
            !upload(&mut r, &mut s, SEC, 2, 100),
            "the larger quota let 300 tunnel bytes through"
        );
        r.udp_gone(&node(1));
        r.udp_opened(2 * SEC, &node(1), small, &mut s).unwrap();
        assert!(upload(&mut r, &mut s, 3 * SEC, 1, 40));
        assert!(
            !upload(&mut r, &mut s, 3 * SEC, 1, 1),
            "the smaller quota let 41 tunnel bytes through"
        );
        assert_eq!((s.quota, r.stats().quota_drops), (3, 3));
    }

    #[test]
    fn the_tunnel_counters_count_each_members_bytes_and_refusals_and_a_stamp_keeps_them() {
        let mut r = relay();
        let mut s = Traced::default();
        r.udp_opened(0, &node(1), BASE, &mut s).unwrap();
        assert!(upload(&mut r, &mut s, SEC, 1, 60));
        assert!(!upload(&mut r, &mut s, SEC, 1, 60));
        r.udp_heard(2 * SEC, &node(1), &mut s).unwrap();
        assert!(upload(&mut r, &mut s, 11 * SEC, 1, 70));
        let u = r.usage(&node(1), Via::Tunnel).unwrap();
        assert_eq!(
            (u.since, u.window_start, u.window_bytes, u.total_bytes, u.refused),
            (0, 11 * SEC, 70, 130, 1)
        );
        assert!(r.usage(&node(1), Via::Carrier).is_none());
        // a set quota reaches the UDP session too, from its next window
        let small = Quota { bytes: 10, ..BASE };
        assert!(r.set_quota(&node(1), small));
        assert!(
            upload(&mut r, &mut s, 12 * SEC, 1, 30),
            "the new quota cut into the running window"
        );
        assert!(!upload(&mut r, &mut s, 21 * SEC, 1, 11));
        assert_eq!(r.usage(&node(1), Via::Tunnel).unwrap().quota, small);
        let seen: usize = r
            .members()
            .filter(|(n, v, _)| **n == node(1) && *v == Via::Tunnel)
            .count();
        assert_eq!(seen, 1);
    }

    #[test]
    fn a_udp_session_the_host_never_registered_is_not_charged() {
        let mut r = relay();
        let mut s = Traced::default();
        for _ in 0..3 {
            assert!(upload(&mut r, &mut s, SEC, 1, 100));
        }
        assert!(r.usage(&node(1), Via::Tunnel).is_none());
        assert_eq!(r.members().count(), 0);
    }

    #[test]
    fn the_udp_counters_are_bounded_by_the_udp_table_and_start_again_with_each_udp_session() {
        let mut r = relay();
        let mut s = Traced::default();
        r.udp_opened(0, &node(1), BASE, &mut s).unwrap();
        r.udp_opened(0, &node(2), BASE, &mut s).unwrap();
        assert!(upload(&mut r, &mut s, SEC, 1, 30));
        assert_eq!(r.udp_opened(SEC, &node(3), BASE, &mut s), Err(Reject::SessionsFull));
        assert!(r.usage(&node(3), Via::Tunnel).is_none());
        assert_eq!(r.usage(&node(1), Via::Tunnel).unwrap().total_bytes, 30);
        r.udp_gone(&node(1));
        assert!(r.usage(&node(1), Via::Tunnel).is_none());
        r.udp_opened(2 * SEC, &node(3), BASE, &mut s).unwrap();
        assert!(upload(&mut r, &mut s, 3 * SEC, 3, 30));
        // another session of the member keeps the window and the counters
        let small = Quota { bytes: 10, ..BASE };
        r.udp_opened(4 * SEC, &node(3), small, &mut s).unwrap();
        let u = r.usage(&node(3), Via::Tunnel).unwrap();
        assert_eq!(
            (u.since, u.total_bytes, u.window_bytes, u.next),
            (2 * SEC, 30, 30, small)
        );
        r.udp_gone(&node(3));
        r.udp_opened(5 * SEC, &node(3), BASE, &mut s).unwrap();
        let u = r.usage(&node(3), Via::Tunnel).unwrap();
        assert_eq!((u.since, u.total_bytes, u.window_bytes), (5 * SEC, 0, 0));
        assert_eq!(r.members().count(), 2);
    }
}
