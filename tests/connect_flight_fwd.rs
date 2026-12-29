//! `RELAY_FWD` lasts until the handshake is done: a dial that started without a usable record keeps our home relay in
//! its flight until its handshake completes, even when it reported `Connected` at once on a cached allow.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::too_many_lines
)]

mod connect_common;

use core::net::SocketAddr;

use connect_common::{SEC, big_stack, ed, id, record_bytes};
use pinc_connect::carrier::DnsAnswer;
use pinc_connect::client::{Config, Connectivity, Port, RelayCfg};
use pinc_connect::record::{self, MAX_RECORD_LEN, Reach, RecordFields};
use pinc_connect::relay::datagram::Datagram;
use pinc_core::{
    Command, CommandError, Event, Events, NodeStats, PeerInfo, Reply, Role, SessionId, SessionStats, Value,
};
use pinc_crypto::{Drbg, NodeId, Software};
use pinc_security::{Alpn, ConnId, Env};
use pinc_tests::Host;

const MS: u64 = 1_000_000;

/// Session 1 is an established, validated hub session; session 2 is a dial in handshake with `retx` resends. The
/// node's handshake round trip is 300 ms (slow). Every `FlightPaths` the layer sends is kept.
struct Stub {
    route: (SocketAddr, SocketAddr),
    now: u64,
    retx: u64,
    next: u64,
    /// The highest session number of a dial in handshake (the hub is session 1).
    dials: u64,
    /// Whether the dials have ended: the endpoint knows none of them.
    gone: bool,
    /// The addresses of every `FlightPaths`, by session.
    lists: Vec<(SessionId, Vec<SocketAddr>)>,
    /// Whether each of them skipped the primary path.
    skips: Vec<bool>,
    /// What every `Connect` was given.
    connects: Vec<Vec<SocketAddr>>,
    /// The node has no IPv6 interface.
    v4_only: bool,
    /// `Connect` makes a quiet-parent probe, which takes any address and fails only when it lapses.
    probe: bool,
}

impl Port for Stub {
    type Src = pinc_transport::stream::NoSource;

    fn command(&mut self, _: u64, cmd: Command<'_, Self::Src>) -> Result<Reply, CommandError> {
        let value = match cmd {
            Command::Connect { addrs, .. } => {
                self.connects.push(addrs.to_vec());
                if !self.probe && !addrs.iter().any(|a| self.can_route(a)) {
                    return Err(CommandError::NoRoute);
                }
                self.next += 1;
                Value::Session(SessionId(self.next))
            }
            Command::FlightPaths {
                session,
                addrs,
                skip_primary,
            } => {
                self.lists.push((session, addrs.to_vec()));
                self.skips.push(skip_primary);
                Value::None
            }
            _ => Value::None,
        };
        Ok(Reply {
            value,
            events: Events::default(),
        })
    }

    fn can_route(&self, remote: &SocketAddr) -> bool {
        !(self.v4_only && remote.is_ipv6())
    }

    fn stats(&self, session: SessionId) -> Option<SessionStats> {
        let hub = session == SessionId(1);
        let transport = pinc_transport::conn::Stats {
            handshake_retransmits: self.retx,
            ..Default::default()
        };
        (session.0 == 1 || ((2..=self.dials).contains(&session.0) && !self.gone)).then(|| SessionStats {
            session,
            node: None,
            alpn: None,
            role: Role::Hub,
            gossip: false,
            dialer: true,
            established: hub,
            allowed: true,
            path: None,
            route: hub.then_some(self.route),
            thin: false,
            held: 0,
            held_dropped: 0,
            pto: 0,
            pto_count: 0,
            path_validated: hub,
            heard: self.now,
            heard_any: self.now,
            pulse_due: false,
            last_app: 0,
            last_write: 0,
            sub: false,
            answered: true,
            transport,
        })
    }

    fn node(&self) -> Option<NodeStats> {
        Some(NodeStats {
            sessions: 2,
            half_open: 1,
            lrtt: 300 * MS,
            tgr: 0,
            hs_floor: 0,
            thin: true,
            ledger: 0,
            datagrams_in: 0,
            datagrams_out: 0,
            dropped_in: 0,
            dropped_out: 0,
            reach_dropped: 0,
            ext_dropped: 0,
            held_by_ledger: 0,
            stalled_in: 0,
            events_dropped: 0,
            events_lost: 0,
            fragments_held: 0,
            fragments_replayed: 0,
            fragments_expired: 0,
            fragments_evicted: 0,
            fragments_waiting: 0,
            holders_refused: 0,
            first_too_short: 0,
            stateless_rejects: 0,
            stateless_refused: 0,
            events_queued: 0,
            backlog_refused: 0,
            owed: 0,
            retries_sent: 0,
            retries_waiting: 0,
            retries_dropped: 0,
            token_admitted: 0,
            token_half_open: 0,
            token_refused: 0,
            token_waiting: 0,
            token_queued: 0,
            token_served: 0,
            token_evicted: 0,
            first_window_bytes: 0,
            first_window_held: 0,
        })
    }

    fn peer(&self, _: &pinc_crypto::NodeId) -> Option<PeerInfo> {
        None
    }

    fn reach_body(&self, _: SessionId, _: &mut [u8; pinc_core::REACH_BODY_MAX]) -> usize {
        0
    }

    fn by_conn_id(&self, _: &ConnId) -> Option<SessionStats> {
        None
    }
}

/// A node whose home relay is the hub, up after its address discovery: the layer, the stub endpoint, the random
/// source, the time, the hub's id and the other relay's id.
fn home_up() -> (Box<Connectivity<Software, 2, 4>>, Stub, Drbg, u64, NodeId, NodeId) {
    let host = Box::new(Host::new(0x41, "192.168.1.2:4433".parse().unwrap(), 1000 * SEC));
    let (hub, other) = (id(&ed(0x77)), id(&ed(0x78)));
    let hub_udp: SocketAddr = "203.0.113.10:4433".parse().unwrap();
    let local: SocketAddr = "192.168.1.2:4433".parse().unwrap();
    let mut relays = [None; 2];
    relays[0] = Some(RelayCfg {
        id: other,
        udp: Some("203.0.113.11:4433".parse().unwrap()),
        tcp: None,
        ws: None,
    });
    relays[1] = Some(RelayCfg {
        id: hub,
        udp: Some(hub_udp),
        tcp: Some("203.0.113.10:443".parse().unwrap()),
        ws: None,
    });
    let cfg = Config {
        me: host.identity.node_id(),
        identity: host.identity,
        relays,
        phone: false,
        restarted: false,
        start: 1000 * SEC,
        v6: false,
        keep_learn: false,
    };
    let mut conn: Box<Connectivity<Software, 2, 4>> =
        Box::new(Connectivity::new(cfg, host.prekey_info.clone(), Software, 7));
    conn.set_local(&[local]);
    let mut ep = Stub {
        route: (local, hub_udp),
        now: 1000 * SEC,
        retx: 0,
        next: 0,
        dials: 2,
        gone: false,
        lists: Vec::new(),
        skips: Vec::new(),
        connects: Vec::new(),
        v4_only: false,
        probe: false,
    };
    let mut drbg = Drbg::new(&[0x62; 32]);
    let mut buf = vec![0u8; 2048];
    let mut t = 1000 * SEC + SEC;
    // The hub answers the address discovery and becomes the home relay.
    while conn.home() != Some(1) && t < 1000 * SEC + 3 * SEC {
        t += 50 * MS;
        let mut env = Env {
            provider: &Software,
            now: t,
            drbg: &mut drbg,
        };
        conn.drive(t, &mut ep, &mut env, None);
        while let Some((_, to, n)) = conn.poll_udp_from(&mut buf) {
            if to == hub_udp
                && let Ok(Datagram::Qad { nonce }) = Datagram::decode(&buf[..n])
            {
                let mut out = [0u8; 64];
                let m = Datagram::Qadr {
                    nonce,
                    addr: "198.51.100.7:4433".parse().unwrap(),
                }
                .encode(&mut out)
                .unwrap();
                conn.handle_udp(t + 20 * MS, hub_udp, &out[..m]);
            }
        }
    }
    assert_eq!(conn.home(), Some(1), "the hub became the home relay");
    ep.now = t;
    (conn, ep, drbg, t, hub, other)
}

/// `RELAY_FWD` lasts until the handshake is done. A dial with a cached allow reports `Connected` at once, before its
/// handshake; the answer to its lookup then names the peer's relay, and our home relay stays in the flight, because the
/// peer may answer on the copy that came through it.
#[test]
fn an_early_connected_keeps_the_home_relay_in_the_flight_of_a_dial_without_a_record() {
    big_stack(|| {
        let (mut conn, mut ep, mut drbg, mut t, hub, other) = home_up();
        let hub_udp: SocketAddr = "203.0.113.10:4433".parse().unwrap();
        // Session 1 (the hub, established in the stub) comes first, so the dial below is session 2, in its handshake.
        conn.dial(t, &mut ep, hub, b"pinc/hub", Role::Hub, &[hub_udp]).unwrap();
        let peer_kp = ed(0x79);
        let peer = id(&peer_kp);
        let dial = conn.dial(t, &mut ep, peer, b"app/1", Role::Other, &[]).unwrap();
        assert_eq!(dial, SessionId(2));
        conn.observe(
            t,
            &mut ep,
            &Event::Connected {
                session: dial,
                node: peer,
                alpn: Alpn::new(b"app/1").unwrap(),
                resumed: false,
            },
        );
        // The answer: the peer is homed on the other relay.
        let rec = record_bytes(&peer_kp, other, 1);
        let mut out = [0u8; 1500];
        let n = Datagram::DnsReply {
            peer,
            answer: DnsAnswer::Record(&rec),
        }
        .encode(&mut out)
        .unwrap();
        t += 40 * MS;
        assert!(conn.handle_udp(t, hub_udp, &out[..n]));
        let mut env = Env {
            provider: &Software,
            now: t,
            drbg: &mut drbg,
        };
        conn.drive(t, &mut ep, &mut env, None);
        let list = ep
            .lists
            .iter()
            .rev()
            .find(|(s, _)| *s == dial)
            .map(|(_, l)| l.clone())
            .expect("the answer set the paths of the dial");
        assert!(list.contains(&conn.path_addr(0, &peer)), "the peer's relay: {list:?}");
        assert!(
            list.contains(&conn.path_addr(1, &peer)),
            "our home relay stays in the flight until the handshake is done: {list:?}"
        );
    });
}

/// Drive the dial `dial` through its tries `2..=until`, and return the `FlightPaths` each one made: whether it skipped
/// the primary path, and the addresses it named.
fn retries(
    conn: &mut Connectivity<Software, 2, 4>,
    ep: &mut Stub,
    drbg: &mut Drbg,
    t: &mut u64,
    until: u64,
) -> Vec<(bool, Vec<SocketAddr>)> {
    let first = ep.skips.len();
    for retx in 1..until {
        ep.retx = retx;
        *t += SEC;
        ep.now = *t;
        let mut env = Env {
            provider: &Software,
            now: *t,
            drbg: &mut *drbg,
        };
        conn.drive(*t, ep, &mut env, None);
    }
    ep.skips[first..]
        .iter()
        .zip(&ep.lists[first..])
        .map(|(skip, (_, l))| (*skip, l.clone()))
        .collect()
}

/// A dial to a peer with a candidate address the node has no route for (an IPv6 address on a node with no IPv6
/// interface) leaves that address out before anything chooses among the candidates (pinc#804): the endpoint is given
/// the relay path, and no later try is skipped as if the path were not the one the dial took or sent nowhere. With no
/// record the candidates are the hint and the home relay, and with no round trip known the later sends take one of
/// them each, the hint included unless it is left out.
#[test]
fn a_dial_leaves_out_an_address_the_node_has_no_route_for_in_every_try() {
    big_stack(|| {
        let (mut conn, mut ep, mut drbg, mut t, hub, _) = home_up();
        ep.v4_only = true;
        conn.dial(t, &mut ep, hub, b"pinc/hub", Role::Hub, &[]).unwrap();
        let v6: SocketAddr = "[2001:db8::2]:4433".parse().unwrap();
        let peer = id(&ed(0x79));
        let relay_path = conn.path_addr(1, &peer);
        let dial = conn.dial(t, &mut ep, peer, b"app/1", Role::Other, &[v6]).unwrap();
        assert_eq!(dial, SessionId(2));
        let dialed: Vec<_> = ep.connects.iter().skip(1).cloned().collect();
        assert_eq!(
            dialed,
            vec![vec![relay_path]],
            "the dial went to the routable candidate"
        );
        let tries = retries(&mut conn, &mut ep, &mut drbg, &mut t, 4);
        assert!(
            tries.iter().all(|(skip, list)| !skip && !list.contains(&v6)),
            "a retry skipped the path the dial took or named the address with no route: {tries:?}"
        );
    });
}

/// The same dial while an older session with the peer is quiet: the endpoint then makes a probe, which takes any
/// address and only fails when it lapses, so it must be given the routable address from the start, and the retries
/// that follow name the path the lapse will connect on.
#[test]
fn a_quiet_parent_probe_is_given_only_the_addresses_the_node_has_a_route_for() {
    big_stack(|| {
        let (mut conn, mut ep, mut drbg, mut t, hub, _) = home_up();
        ep.v4_only = true;
        ep.probe = true;
        conn.dial(t, &mut ep, hub, b"pinc/hub", Role::Hub, &[]).unwrap();
        let v6: SocketAddr = "[2001:db8::2]:4433".parse().unwrap();
        let peer = id(&ed(0x79));
        let relay_path = conn.path_addr(1, &peer);
        conn.dial(t, &mut ep, peer, b"app/1", Role::Other, &[v6]).unwrap();
        let dialed: Vec<_> = ep.connects.iter().skip(1).cloned().collect();
        assert_eq!(
            dialed,
            vec![vec![relay_path]],
            "the probe was given an address with no route"
        );
        let tries = retries(&mut conn, &mut ep, &mut drbg, &mut t, 4);
        assert!(
            tries.iter().all(|(skip, _)| !skip),
            "a retry after the probe sent nowhere: {tries:?}"
        );
    });
}

/// The answer to a lookup names an address the node has no route for beside the peer's relay: neither the paths it adds
/// to the dial nor the retries that choose among the candidates name it.
#[test]
fn a_record_with_an_address_the_node_has_no_route_for_adds_no_path_for_it_and_no_retry_takes_it() {
    big_stack(|| {
        let (mut conn, mut ep, mut drbg, mut t, hub, other) = home_up();
        ep.v4_only = true;
        let hub_udp: SocketAddr = "203.0.113.10:4433".parse().unwrap();
        conn.dial(t, &mut ep, hub, b"pinc/hub", Role::Hub, &[hub_udp]).unwrap();
        let peer_kp = ed(0x79);
        let peer = id(&peer_kp);
        let dial = conn.dial(t, &mut ep, peer, b"app/1", Role::Other, &[]).unwrap();
        let v6: SocketAddr = "[2001:db8::2]:4433".parse().unwrap();
        let mut rec = vec![0u8; MAX_RECORD_LEN];
        let fields = RecordFields {
            home: other,
            seq: 1,
            reach: Reach::Public,
            addrs: &[v6],
            hints: b"",
        };
        let n = record::sign(&peer_kp, &fields, &mut rec).unwrap();
        let mut out = [0u8; 1500];
        let n = Datagram::DnsReply {
            peer,
            answer: DnsAnswer::Record(&rec[..n]),
        }
        .encode(&mut out)
        .unwrap();
        t += 40 * MS;
        assert!(conn.handle_udp(t, hub_udp, &out[..n]));
        let mut env = Env {
            provider: &Software,
            now: t,
            drbg: &mut drbg,
        };
        conn.drive(t, &mut ep, &mut env, None);
        let tries = retries(&mut conn, &mut ep, &mut drbg, &mut t, 4);
        let named: Vec<_> = ep.lists.iter().filter(|(s, _)| *s == dial).collect();
        assert!(named.len() > 2, "the answer and the retries each set paths: {named:?}");
        assert!(
            named.iter().all(|(_, l)| !l.contains(&v6)),
            "a path to the address with no route was named: {named:?}"
        );
        assert!(
            tries.iter().all(|(skip, l)| !skip || !l.is_empty()),
            "a retry skipped the primary path and named none: {tries:?}"
        );
    });
}

/// A hub dial that goes to one UDP address first (a restarted node, or one that started more than 10 s ago) takes the
/// first the node can route to, not the first listed.
#[test]
fn a_restarted_hub_dial_goes_to_the_first_udp_address_the_node_can_route_to() {
    big_stack(|| {
        let (mut conn, mut ep, _, mut t, hub, _) = home_up();
        ep.v4_only = true;
        t += 20 * SEC;
        let v6: SocketAddr = "[2001:db8::10]:4433".parse().unwrap();
        let v4: SocketAddr = "203.0.113.10:4433".parse().unwrap();
        conn.dial(t, &mut ep, hub, b"pinc/hub", Role::Hub, &[v6, v4]).unwrap();
        assert_eq!(
            ep.connects,
            vec![vec![v4]],
            "the first flight went to an address with no route"
        );
    });
}

/// A pending dial that ended drops its lookup, however many end in one drive (the table holds as many as there are
/// lookups, not eight).
#[test]
fn twelve_dials_that_end_in_one_drive_all_drop_their_lookups() {
    big_stack(|| {
        let (mut conn, mut ep, mut drbg, mut t, hub, _) = home_up();
        let hub_udp: SocketAddr = "203.0.113.10:4433".parse().unwrap();
        conn.dial(t, &mut ep, hub, b"pinc/hub", Role::Hub, &[hub_udp]).unwrap();
        for tag in 0..12u8 {
            conn.dial(t, &mut ep, id(&ed(0xa0 + tag)), b"app/1", Role::Other, &[])
                .unwrap();
        }
        ep.dials = 13;
        assert_eq!(conn.lookups_outstanding(), 12, "a lookup for each pending dial");
        ep.gone = true;
        t += 10 * MS;
        let mut env = Env {
            provider: &Software,
            now: t,
            drbg: &mut drbg,
        };
        conn.drive(t, &mut ep, &mut env, None);
        assert_eq!(conn.lookups_outstanding(), 0, "a dial that ended kept its lookup");
    });
}

/// The restart rule: a relay control datagram does not end the restart. A node that just restarted defers its home
/// carrier dial by the restart defer; the first relay datagram must not clear that, or a restarted node dials its home
/// carrier at once and the defer never runs.
#[test]
fn a_relay_datagram_does_not_end_the_restart_defer_of_the_home_carrier() {
    big_stack(|| {
        let host = Box::new(Host::new(0x42, "192.168.1.2:4433".parse().unwrap(), 1000 * SEC));
        let relay = id(&ed(0x77));
        let relay_udp: SocketAddr = "203.0.113.10:4433".parse().unwrap();
        let local: SocketAddr = "192.168.1.2:4433".parse().unwrap();
        let mut relays = [None; 2];
        relays[0] = Some(RelayCfg {
            id: relay,
            udp: Some(relay_udp),
            // A carrier address: a relay reached over UDP only is never dialed, so it has no defer to keep.
            tcp: Some("203.0.113.10:443".parse().unwrap()),
            ws: None,
        });
        let cfg = Config {
            me: host.identity.node_id(),
            identity: host.identity,
            relays,
            phone: false,
            restarted: true,
            start: 1000 * SEC,
            v6: false,
            keep_learn: false,
        };
        let mut conn: Box<Connectivity<Software, 2, 4>> =
            Box::new(Connectivity::new(cfg, host.prekey_info.clone(), Software, 7));
        conn.set_local(&[local]);
        let mut ep = Stub {
            route: (local, relay_udp),
            now: 1000 * SEC,
            retx: 0,
            next: 0,
            dials: 2,
            gone: false,
            lists: Vec::new(),
            skips: Vec::new(),
            connects: Vec::new(),
            v4_only: false,
            probe: false,
        };
        let mut drbg = Drbg::new(&[0x63; 32]);
        // A tunnelled packet from the relay: a relay control datagram, the kind a quiet node still hears.
        let packet = [0x40u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
        let mut out = [0u8; 64];
        let n = Datagram::Spl {
            src: relay,
            flag: 0,
            packet: &packet,
        }
        .encode(&mut out)
        .unwrap();
        let t = 1000 * SEC + 20 * MS;
        assert!(conn.handle_udp(t, relay_udp, &out[..n]));
        assert!(conn.shared().restarted, "a relay datagram does not end the restart");
        // The relay answers the address discovery and becomes the home; that is what starts the home carrier's
        // dial, so the defer has to hold here.
        let mut env = Env {
            provider: &Software,
            now: t,
            drbg: &mut drbg,
        };
        let mut now = t;
        while conn.home() != Some(0) && now < t + 3 * SEC {
            now += 50 * MS;
            env.now = now;
            conn.drive(now, &mut ep, &mut env, None);
            while let Some((_, to, n)) = conn.poll_udp_from(&mut out) {
                if to == relay_udp
                    && let Ok(Datagram::Qad { nonce }) = Datagram::decode(&out[..n])
                {
                    let m = Datagram::Qadr {
                        nonce,
                        addr: "198.51.100.7:4433".parse().unwrap(),
                    }
                    .encode(&mut out)
                    .unwrap();
                    conn.handle_udp(now + 20 * MS, relay_udp, &out[..m]);
                }
            }
        }
        assert_eq!(conn.home(), Some(0), "the relay became the home");
        env.now = now + 100 * MS;
        conn.tick(now + 100 * MS, &mut env, None);
        conn.drive(now + 100 * MS, &mut ep, &mut env, None);
        assert_eq!(
            conn.carrier_state(0),
            pinc_connect::client::link::State::Down,
            "the home carrier is still inside the restart defer"
        );
        env.now = now + pinc_connect::client::link::rule::DEFER + MS;
        conn.tick(now + pinc_connect::client::link::rule::DEFER + MS, &mut env, None);
        conn.drive(
            now + pinc_connect::client::link::rule::DEFER + MS,
            &mut ep,
            &mut env,
            None,
        );
        assert_ne!(
            conn.carrier_state(0),
            pinc_connect::client::link::State::Down,
            "after the defer the home carrier dials"
        );
    });
}
