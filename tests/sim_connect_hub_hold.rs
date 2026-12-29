//! A hub session keeps its direct path to the hub while it is in use, and only then (pinc#802, pinc#803).
//!
//! Both members know the hub's UDP address only, behind symmetric NATs that no hole punch crosses, so every packet of
//! their session between them goes up one hub session's tunnel and down the other's. The hub tunnels down a member's
//! UDP session only while it heard it in the last 20 s, so a member whose direct path to its hub is given up stops
//! receiving. The packets the local application writes for the other member count as use of the hub session; what the
//! other member sends, and the keepalives and acknowledgements of the members' session, do not.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::too_many_lines
)]

mod connect_sim_common;

use connect_sim_common::*;
use pinc_core::{SessionId, is_relay_addr};
use pinc_sim::{NatKind, NodeId, SEC};
use pinc_tests::Cmd;

/// The two members and their hub sessions, each named by the member that dialed it.
struct Members {
    w: World,
    hub: NodeId,
    a: NodeId,
    b: NodeId,
    ha: SessionId,
    hb: SessionId,
}

struct Pair {
    w: World,
    hub: NodeId,
    a: NodeId,
    b: NodeId,
    /// The hub session of the first member.
    ha: SessionId,
    /// The session between the two members, as each of them names it.
    sa: SessionId,
    sb: SessionId,
}

/// The two members dialed their hub at 1 s.
fn members(seed: u64) -> Members {
    let mut w = World::new(seed);
    let (hub, rs) = w.relay(1, relay_ip(10));
    let mut udp_only = rs;
    udp_only.tcp = None;
    udp_only.ws = None;
    let na = w.nat(NatKind::Symmetric, ext(1), 120 * SEC, 7200 * SEC);
    let nb = w.nat(NatKind::Symmetric, ext(2), 120 * SEC, 7200 * SEC);
    let a = w.client_behind(&client_spec(0xa1, priv_addr(1), &[udp_only]), na);
    let b = w.client_behind(&client_spec(0xb1, priv_addr(2), &[udp_only]), nb);
    let hub_id = w.relay_node(hub).id();
    for member in [a, b] {
        w.sim.command(
            secs(1),
            member,
            Cmd::Dial {
                node: hub_id,
                hints: vec![udp_only.udp.unwrap()],
                role: pinc_core::Role::Hub,
            },
        );
    }
    w.run(secs(5));
    let ha = w.connected(a).expect("the hub session of the first member is up");
    let hb = w.connected(b).expect("the hub session of the second member is up");
    Members { w, hub, a, b, ha, hb }
}

/// The members, and `a` dialed `b` at 6 s.
fn pair(seed: u64) -> Pair {
    let Members {
        mut w, hub, a, b, ha, ..
    } = members(seed);
    w.dial(secs(6), a, b, vec![]);
    w.run(secs(20));
    let sa = w
        .client(a)
        .dialed
        .iter()
        .copied()
        .find(|s| *s != ha)
        .expect("the dial to the other member");
    let sb = w.incoming(b).expect("the other member has the session");
    Pair {
        w,
        hub,
        a,
        b,
        ha,
        sa,
        sb,
    }
}

/// Whether the hub session `s` of member `n` still runs on its direct path to the hub, not on the relay path.
fn direct(w: &World, n: NodeId, s: SessionId) -> bool {
    w.client(n)
        .session_stats(s)
        .is_some_and(|st| st.route.is_some_and(|(_, r)| !is_relay_addr(&r)))
}

/// With nothing tunnelling through it, a hub session keeps its direct path through the hold window of the keepalive
/// (pinc#802): its pings are timed from the last packet of that path, and the pings of its relay path do not postpone
/// them. A path left silent for 15 s is given up, and the hub then no longer tunnels down to the member.
#[test]
fn a_hub_session_keeps_its_direct_path_for_100_seconds() {
    big(|| {
        let mut m = members(94);
        for t in (10..=100).step_by(10) {
            m.w.run(secs(t));
            for (n, s) in [(m.a, m.ha), (m.b, m.hb)] {
                assert!(
                    direct(&m.w, n, s),
                    "at {t} s the hub session left its direct path\n{}",
                    m.w.dump(n)
                );
            }
        }
    });
}

/// From 20 s to `until` s, every 5 s each member sends the other four bytes, which must have arrived 5 s later. Each
/// send is a stream of its own that ends with the write, so the session never runs out of streams.
fn call_every_five_seconds(p: &mut Pair, until: u64) {
    let mut at = 20;
    let (mut seen_a, mut seen_b) = (0, 0);
    while at < until {
        p.w.sim.command(
            secs(at),
            p.a,
            Cmd::SendOneWay {
                session: p.sa,
                data: b"ping".to_vec(),
            },
        );
        p.w.sim.command(
            secs(at) + 100 * pinc_sim::MS,
            p.b,
            Cmd::SendOneWay {
                session: p.sb,
                data: b"pong".to_vec(),
            },
        );
        p.w.run(secs(at + 5));
        let got_b = p.w.client(p.b).host.received(p.sb).len();
        let got_a = p.w.client(p.a).host.received(p.sa).len();
        assert!(
            got_b == seen_b + 4 && got_a == seen_a + 4,
            "the calls of {at} s did not arrive: the second member got {} bytes, the first {}\n{}",
            got_b - seen_b,
            got_a - seen_a,
            p.w.dump(p.a)
        );
        (seen_a, seen_b) = (got_a, got_b);
        at += 5;
    }
}

#[test]
fn two_members_that_reach_each_other_only_through_their_hub_exchange_a_call_every_5_seconds_for_100_seconds() {
    big(|| {
        let mut p = pair(91);
        call_every_five_seconds(&mut p, 120);
        let stats = p.w.relay_node(p.hub).relay.stats();
        assert!(
            stats.tunnel > 0 && stats.carrier == 0,
            "all of it went by the tunnel: {stats:?}"
        );
    });
}

#[test]
fn two_members_that_reach_each_other_only_through_their_hub_exchange_a_call_every_5_seconds_for_220_seconds() {
    big(|| {
        let mut p = pair(92);
        call_every_five_seconds(&mut p, 240);
    });
}

/// The datagrams the first member sent from `from` s to `to` s. Once its session with the other member has ended these
/// are its hub session's: the pings of whichever path the session runs on.
fn sent(p: &Pair, from: u64, to: u64) -> usize {
    p.w.client(p.a)
        .tx_log
        .iter()
        .filter(|(t, _, _)| *t >= secs(from) && *t < secs(to))
        .count()
}

/// What keeps a hub session that nothing tunnels through from being pinged for ever: the packets of the members'
/// session count as its use only while the application moves data on it, not its own keepalives, and the hold window of
/// the keepalive ends 120 s after the last of them. The last call leaves at 55 s and the members' session ends by
/// itself at about 187 s. From 200 s the first member's hub session is pinged at its idle interval, a handful of
/// datagrams in 120 s; held every 14 s, or on its relay path every 5 s, it would send 9 or more. (The hub here has no
/// carrier, so the session ends of its own idle timeout once its direct path is given up, as it does without the fix.)
#[test]
fn a_hub_session_nothing_tunnels_through_goes_back_to_its_idle_interval() {
    big(|| {
        let mut p = pair(93);
        call_every_five_seconds(&mut p, 60);
        p.w.run(secs(330));
        let idle = sent(&p, 200, 320);
        assert!(idle <= 6, "{idle} datagrams in 120 s of an idle hub session");
    });
}

/// A peer that sends on its session with us every 15 s, while our own application stays silent, does not hold our hub
/// session: only what the local application writes counts as its use. The hold window ends at about 121 s and the
/// direct path is given up 15 s later; held by the peer's data it would be pinged on for as long as the peer sends.
#[test]
fn a_peer_that_sends_every_15_seconds_does_not_hold_our_hub_session() {
    big(|| {
        let mut p = pair(95);
        let mut at = 20;
        while at < 300 {
            p.w.sim.command(
                secs(at),
                p.b,
                Cmd::SendOneWay {
                    session: p.sb,
                    data: b"push".to_vec(),
                },
            );
            at += 15;
        }
        p.w.run(secs(200));
        assert!(
            !direct(&p.w, p.a, p.ha),
            "the peer's data held our hub session on its direct path\n{}",
            p.w.dump(p.a)
        );
    });
}

/// Every session of the peer counts, not the first one found: the first member writes only on a second session with the
/// other member, the root session stays idle, and the hub session is still on its direct path long after the hold
/// window of its own handshake.
#[test]
fn a_write_on_any_session_with_the_peer_keeps_the_hub_session_while_the_others_are_idle() {
    big(|| {
        let mut p = pair(96);
        p.w.dial(secs(25), p.b, p.a, vec![]);
        p.w.run(secs(30));
        let y = p.w.incoming(p.a).expect("the session the second member dialed");
        assert_ne!(y, p.sa);
        let mut at = 30;
        while at < 200 {
            p.w.sim.command(
                secs(at),
                p.a,
                Cmd::SendOneWay {
                    session: y,
                    data: b"ping".to_vec(),
                },
            );
            at += 10;
        }
        p.w.run(secs(200));
        assert!(
            direct(&p.w, p.a, p.ha),
            "the writes on the second session did not hold the hub session\n{}",
            p.w.dump(p.a)
        );
    });
}
