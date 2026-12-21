//! Test-only observation of the recovery engine, for trace validation (cargo feature `trace`, off by default).
//!
//! [`Recovery::trace_view`] shows the state the loss recovery works on: the sent ring slot by slot, the byte
//! accounts, the round-trip estimate, the probe timer, the paths and the reorder lens. Nothing here is compiled
//! without the feature, and nothing here feeds back into the engine.

use alloc::vec::Vec;

use super::engine::{PathKind, Recovery};
use super::sent::{State, is_ghost_data};

/// One slot of the sent ring.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlotView {
    /// The packet number.
    pub pn: u64,
    /// The send time.
    pub time: u64,
    /// The datagram size.
    pub size: u32,
    /// The path the packet left on.
    pub path: u8,
    /// A repair packet.
    pub repair: bool,
    /// A path MTU probe.
    pub probe: bool,
    /// Per frame: whether a ghost keeps it (stream data without an end).
    pub frames: Vec<bool>,
    /// 0 in flight, 1 declared lost (a ghost), 2 done.
    pub state: u8,
    /// When the packet was declared lost (0 unless the state is 1).
    pub lost_at: u64,
}

/// The state of a recovery engine.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecoveryView {
    /// The ring, oldest first.
    pub slots: Vec<SlotView>,
    /// The largest packet number sent.
    pub largest_sent: Option<u64>,
    /// The largest packet number acknowledged.
    pub largest_acked: Option<u64>,
    /// Bytes of recorded packets sent, acknowledged, declared lost, and in flight.
    pub bytes: [u64; 4],
    /// Recorded packets in flight.
    pub in_flight_packets: u32,
    /// The loss timer.
    pub loss_time: Option<u64>,
    /// Consecutive probe timeouts.
    pub pto_count: u32,
    /// When the probe timer last fired.
    pub last_pto: u64,
    /// The peer sleeps.
    pub asleep: bool,
    /// The link is down.
    pub link_down: bool,
    /// When the peer was last heard.
    pub last_heard: u64,
    /// The newest time any call carried.
    pub clock: u64,
    /// The node's peak round trip and the handshake round trip.
    pub node_rtt: [u64; 2],
    /// The latest, smoothed, variation and minimum round trip, and whether the estimate has a sample.
    pub rtt: (Option<u64>, u64, u64, Option<u64>, bool),
    /// Per path: relay or not.
    pub relay: Vec<bool>,
    /// Per path: the round trip last measured on it.
    pub path_rtt: Vec<u64>,
    /// Per path: the reorder extent and when it was last seen.
    pub reorder: Vec<(u64, Option<u64>)>,
    /// The active path.
    pub active: u8,
    /// When the active path last changed.
    pub flip_at: Option<u64>,
    /// The send times of lost packets kept for a late acknowledgement, in insertion order.
    pub late_sends: Vec<(u64, u64)>,
    /// The packet number whose loss by the first probe timeout saved the window.
    pub saved: Option<u64>,
    /// When the ghosts were last looked at.
    pub ghost_scan: u64,
    /// The send time of the largest acknowledged packet.
    pub largest_acked_time: u64,
    /// The next time a timer must run.
    pub next_timeout: Option<u64>,
}

impl<const N: usize> Recovery<N> {
    /// The state of the engine, for trace validation.
    pub fn trace_view(&self) -> RecoveryView {
        let slots = (0..N)
            .map_while(|i| self.ring.get(i))
            .map(|s| {
                let (state, lost_at) = match s.state() {
                    State::InFlight => (0, 0),
                    State::Lost(at) => (1, at),
                    State::Done => (2, 0),
                };
                SlotView {
                    pn: s.sent.pn,
                    time: s.sent.time,
                    size: s.sent.size,
                    path: s.sent.path,
                    repair: s.sent.is_repair,
                    probe: s.sent.is_mtu_probe,
                    frames: s.sent.frames.iter().map(is_ghost_data).collect(),
                    state,
                    lost_at,
                }
            })
            .collect();
        RecoveryView {
            slots,
            largest_sent: self.largest_sent,
            largest_acked: self.largest_acked,
            bytes: [
                u64::try_from(self.acct.sent).unwrap_or(u64::MAX),
                u64::try_from(self.acct.acked).unwrap_or(u64::MAX),
                u64::try_from(self.acct.lost).unwrap_or(u64::MAX),
                self.acct.in_flight,
            ],
            in_flight_packets: self.in_flight_packets,
            loss_time: self.loss_time,
            pto_count: self.pto_count,
            last_pto: self.last_pto,
            asleep: self.asleep,
            link_down: self.link_down,
            last_heard: self.last_heard,
            clock: self.clock,
            node_rtt: [self.tgr, self.lrtt],
            rtt: (
                self.rtt.latest(),
                self.rtt.smoothed(),
                self.rtt.rttvar(),
                self.rtt.min_rtt(),
                self.rtt.has_sample(),
            ),
            relay: self.paths.iter().map(|k| *k == PathKind::Relay).collect(),
            path_rtt: self.path_rtt.to_vec(),
            reorder: self.reorder.iter().map(|r| (r.extent, r.seen)).collect(),
            active: self.active,
            flip_at: self.flip_at,
            late_sends: self.late_sends.entries(),
            saved: self.saved_window.map(|w| w.pn),
            ghost_scan: self.ghost_scan,
            largest_acked_time: self.largest_acked_time,
            next_timeout: self.next_timeout(),
        }
    }
}

/// The state of a [`ReceivedPackets`](super::ReceivedPackets) tracker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RxView {
    /// The tracked ranges, `[start, end)`, lowest first.
    pub items: Vec<(u64, u64)>,
    /// Everything below it counts as received.
    pub floor: u64,
    /// Ack-eliciting packets awaiting an acknowledgement.
    pub pending: u32,
    /// When the acknowledgement is due.
    pub due: Option<u64>,
    /// The acknowledgement interval the owner set.
    pub every: Option<u32>,
    /// The path's minimum round trip.
    pub min_rtt: Option<u64>,
    /// Our acknowledgement-carrying packets: (packet number, largest number reported).
    pub sent: Vec<(u64, u64)>,
    /// Confirmations waiting for the floor: (time, largest number confirmed).
    pub confirms: Vec<(u64, u64)>,
    /// The floor the confirmations produced.
    pub confirmed_floor: Option<u64>,
}

/// The state of a [`Cubic`](super::Cubic) controller.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CcView {
    /// The congestion window.
    pub cwnd: u64,
    /// The slow-start threshold.
    pub ssthresh: u64,
    /// The window the last reduction started from.
    pub w_max: u64,
    /// The Reno estimate.
    pub w_est: u64,
    /// The cubic curve's origin in milliseconds.
    pub k_ms: u64,
    /// When the current growth epoch began.
    pub epoch: Option<u64>,
    /// When the last reduction happened.
    pub recovery: Option<u64>,
    /// Consecutive filtered reductions.
    pub streak: u8,
    /// The packet number that ends the current round.
    pub round_end: u64,
    /// The reference minimum round trip of the exit detector.
    pub reference: Option<u64>,
    /// The minimum round trip of the current round.
    pub round_min: Option<u64>,
    /// The samples of the current round.
    pub samples: u32,
    /// The start of the delivery-rate interval.
    pub probe_start: Option<u64>,
    /// The bytes counted in it.
    pub probe_bytes: u64,
    /// The delivery-rate estimate.
    pub rate: u64,
    /// The rate gate's slack for mid-length round trips.
    pub slack: u64,
}

/// `math::sat` (narrow to u64, saturating), for trace validation.
#[must_use]
pub fn sat(v: u128) -> u64 {
    super::math::sat(v)
}

/// `math::icbrt` (the floor cube root), for trace validation.
#[must_use]
pub fn icbrt(n: u128) -> u64 {
    super::math::icbrt(n)
}
