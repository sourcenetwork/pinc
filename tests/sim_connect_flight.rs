//! The first-flight rules in the simulator: `B8` (a late-starting node sends a hub its first flight on the direct
//! address only), `THIN_HS0` (a hub Initial resent under 4 s goes by relay paths only), `THIN_HS` (one path per try on
//! a slow uplink, rotating).
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::too_many_lines,
    clippy::many_single_char_names
)]

mod connect_sim_common;

use std::net::SocketAddr;

use connect_sim_common::*;
use pinc_core::{is_relay_addr, relay_parts};
use pinc_sim::{LanConfig, LinkChange, LinkConfig, MS, SEC, StreamPolicy, Time};
use pinc_tests::{Cmd, Ev};

/// A reach-out message a node received.
fn reach_out(e: &Ev) -> bool {
    matches!(e, Ev::Ep(pinc_core::Event::ReachOut { .. }))
}

/// A hub (relay) the client dials from inside a LAN that drops UDP, so the direct flight is always lost.
fn blocked_hub(seed: u64, one_way: Time) -> (World, pinc_sim::NodeId, pinc_sim::NodeId, SocketAddr) {
    let mut w = World::new(seed);
    let (r, rs) = w.relay(1, relay_ip(10));
    let lan = w.sim.add_lan(LanConfig {
        udp_block: true,
        up: LinkConfig {
            delay: one_way / 2,
            ..LinkConfig::default()
        },
        down: LinkConfig {
            delay: one_way / 2,
            ..LinkConfig::default()
        },
        ..LanConfig::default()
    });
    let a = w.client_in(&client_spec(0xa1, priv_addr(1), &[rs]), lan);
    (w, a, r, rs.udp.unwrap())
}

fn flights(w: &World, a: pinc_sim::NodeId, from: Time, to: Time) -> Vec<(Time, bool)> {
    w.client(a)
        .tx_log
        .iter()
        .filter(|(t, _, len)| *t >= from && *t < to && *len >= 1000)
        .map(|(t, r, _)| (*t, is_relay_addr(r)))
        .collect()
}

#[test]
fn a_late_start_dial_to_a_hub_flies_direct_first_and_the_relay_copy_joins_at_the_first_resend() {
    big(|| {
        let (mut w, a, r, udp) = blocked_hub(71, 10 * MS);
        w.run(secs(15));
        let hub = w.relay_node(r).id();
        // The node started at 0 and dials at 15 s: a late start (more than 10 s).
        w.sim.command(
            secs(15),
            a,
            Cmd::Dial {
                node: hub,
                hints: vec![udp],
                role: pinc_core::Role::Hub,
            },
        );
        w.run(secs(15) + 250 * MS);
        let f = flights(&w, a, secs(15), secs(16));
        assert!(
            !f.is_empty() && f.iter().all(|(_, relay)| !relay),
            "only the direct address before the resend: {f:?}"
        );
        w.run(secs(15) + 400 * MS);
        let f = flights(&w, a, secs(15) + 290 * MS, secs(16));
        assert!(
            f.iter().any(|(t, relay)| *relay && *t >= secs(15) + 300 * MS),
            "the relay copy joined at 300 ms: {f:?}"
        );
        w.run(secs(20));
        assert!(
            w.connected(a).is_some(),
            "the hub session came up through the relay copy\n{}",
            w.dump(a)
        );
        assert!(
            w.relay_node(r).relay.stats().local > 0,
            "the hub's endpoint was reached through the carrier"
        );
        let _ = (SEC, LinkConfig::default(), StreamPolicy::default());
    });
}

#[test]
fn a_restarted_nodes_first_hub_dial_one_second_after_start_flies_direct_first_and_punches_late() {
    big(|| {
        // The node just restarted: its first dial comes 1 s after it came up, far inside the 10 s late-start
        // window, so only the restart flag can make the dial direct-first.
        let mut w = World::new(76);
        let (r, rs) = w.relay(1, relay_ip(10));
        let mut spec = client_spec(0xa1, priv_addr(1), &[rs]);
        spec.restarted = true;
        let a = w.client_public(&spec);
        w.run(secs(1));
        let hub = w.relay_node(r).id();
        let t0 = secs(1);
        w.sim.command(
            t0,
            a,
            Cmd::Dial {
                node: hub,
                hints: vec![rs.udp.unwrap()],
                role: pinc_core::Role::Hub,
            },
        );
        w.run(t0 + 250 * MS);
        let f = flights(&w, a, t0, t0 + 250 * MS);
        assert!(
            !f.is_empty() && f.iter().all(|(_, relay)| !relay),
            "the restarted node's first flight goes to the direct address only: {f:?}"
        );
        w.run(t0 + secs(30));
        assert!(w.connected(a).is_some(), "the hub session came up\n{}", w.dump(a));
        let est = w
            .when(a, |e| {
                matches!(e, pinc_tests::Ev::Ep(pinc_core::Event::Connected { .. }))
            })
            .unwrap();
        assert!(
            est < t0 + 300 * MS,
            "the direct flight was answered before the first resend"
        );
        // The relay path of a direct-first session is withheld at creation and registered 2 s later.
        let relay_tx: Vec<Time> = w
            .client(a)
            .tx_log
            .iter()
            .filter(|(t, to, _)| *t >= t0 && is_relay_addr(to))
            .map(|(t, _, _)| *t)
            .collect();
        assert!(
            relay_tx.first().is_some_and(|t| *t >= t0 + 2 * SEC),
            "the relay path joins at 2 s, not before: {relay_tx:?}"
        );
        // B8 also makes the session born LateHubDirect: its first punch waits 3 s, not FIRST_DELAY.
        let punch = |from: Time, to: Time| {
            w.sim
                .events(r)
                .iter()
                .filter(|(t, e)| *t >= from && *t < to && reach_out(e))
                .count()
        };
        assert_eq!(punch(est, t0 + 3 * SEC), 0, "nothing in the first three seconds");
        assert!(punch(t0 + 3 * SEC, t0 + 4 * SEC) > 0, "the punch ran at three seconds");
    });
}

#[test]
fn a_hub_initial_resent_under_four_seconds_goes_by_the_relay_path_only() {
    big(|| {
        // 1.6 s round trip: the answer through the carrier takes long enough for several tries.
        let (mut w, a, r, udp) = blocked_hub(72, 800 * MS);
        w.run(secs(40));
        let hub = w.relay_node(r).id();
        let t0 = secs(40);
        w.sim.command(
            t0,
            a,
            Cmd::Dial {
                node: hub,
                hints: vec![udp],
                role: pinc_core::Role::Hub,
            },
        );
        w.run(t0 + secs(30));
        let f = flights(&w, a, t0, t0 + secs(30));
        let first = f.first().copied().unwrap();
        assert!(!first.1, "the first try goes to the direct address: {f:?}");
        // The first resend (300 ms) goes by the relay path only, and the direct address stays quiet until the
        // session is established through it.
        let second = f.get(1).copied().unwrap();
        assert!(second.1 && second.0 == t0 + 300 * MS, "the resend is relay-only: {f:?}");
        let est = w
            .when(a, |e| {
                matches!(e, pinc_tests::Ev::Ep(pinc_core::Event::Connected { .. }))
            })
            .unwrap();
        assert!(
            f.iter()
                .filter(|(t, _)| *t > t0 + 100 * MS && *t <= est)
                .all(|(_, relay)| *relay),
            "no direct flight under 4 s: {f:?}"
        );
        assert!(w.connected(a).is_some(), "{}", w.dump(a));
    });
}

/// A client on a slow link (`one_way` each way) with a working UDP path to a relay, and a peer on a normal link.
fn slow_world(seed: u64, one_way: Time) -> (World, pinc_sim::NodeId, pinc_sim::NodeId, pinc_sim::NodeId) {
    let mut w = World::new(seed);
    let (r, rs) = w.relay(1, relay_ip(10));
    let lan = w.sim.add_lan(LanConfig {
        up: LinkConfig {
            delay: one_way / 2,
            ..LinkConfig::default()
        },
        down: LinkConfig {
            delay: one_way / 2,
            ..LinkConfig::default()
        },
        ..LanConfig::default()
    });
    let a = w.client_in(&client_spec(0xa1, priv_addr(1), &[rs]), lan);
    let b = w.client_public(&client_spec(0xb1, priv_addr(2), &[rs]));
    (w, a, b, r)
}

#[test]
fn on_a_slow_uplink_each_try_goes_out_on_one_path_rotating_by_try() {
    big(|| {
        let (mut w, a, b, _r) = slow_world(73, 300 * MS);
        w.run(secs(20));
        assert!(w.client(a).conn.home().is_some());
        let bh1: SocketAddr = "203.0.113.201:4433".parse().unwrap();
        let bh2: SocketAddr = "203.0.113.202:4433".parse().unwrap();
        let t0 = secs(20);
        w.dial(t0, a, b, vec![bh1, bh2]);
        w.run(t0 + secs(2));
        let all: Vec<_> = w
            .client(a)
            .tx_log
            .iter()
            .filter(|(t, _, l)| *t >= t0 && *l >= 1000)
            .map(|(t, r, _)| (*t - t0, *r))
            .collect();
        // Try 1 goes to the second candidate only, try 2 to the third (the relay path) only: one path per try.
        let dest: Vec<SocketAddr> = all.iter().map(|(_, r)| *r).collect();
        assert_eq!(dest[0], bh2, "{all:?}");
        assert!(is_relay_addr(&dest[1]) && dest.len() == 2, "{all:?}");
        assert!(w.connected(a).is_some());
        let sa = w.connected(a).unwrap();
        let st = w.client(a).session_stats(sa).unwrap();
        assert!(
            st.route.is_some_and(|(_, r)| r != bh1 && r != bh2) && st.path_validated,
            "the session left the black holes for a path that answered: {:?}",
            st.route
        );
        let _ = b;
    });
}

/// A slow uplink sends each try on one path, rotating through the candidates: the one path is never an address the
/// node has no route for (pinc#804). The second candidate, which the first try takes, is such an address here.
#[test]
fn on_a_slow_uplink_the_one_path_of_a_try_is_never_an_address_with_no_route() {
    big(|| {
        let (mut w, a, b, _r) = slow_world(75, 300 * MS);
        w.run(secs(20));
        assert!(w.client(a).conn.home().is_some());
        let bh: SocketAddr = "203.0.113.201:4433".parse().unwrap();
        let v6: SocketAddr = "[2001:db8::2]:4433".parse().unwrap();
        let t0 = secs(20);
        w.dial(t0, a, b, vec![bh, v6]);
        w.run(t0 + secs(10));
        assert!(
            w.connected(a).is_some(),
            "the dial failed with no route to the address its first try chose\n{}",
            w.dump(a)
        );
    });
}

#[test]
fn a_direct_first_hub_session_that_came_up_at_once_gets_its_relay_path_two_seconds_after_creation() {
    big(|| {
        let mut w = World::new(74);
        let (r, rs) = w.relay(1, relay_ip(10));
        let a = w.client_public(&client_spec(0xa1, priv_addr(1), &[rs]));
        w.run(secs(15));
        let hub = w.relay_node(r).id();
        let t0 = secs(15);
        w.sim.command(
            t0,
            a,
            Cmd::Dial {
                node: hub,
                hints: vec![rs.udp.unwrap()],
                role: pinc_core::Role::Hub,
            },
        );
        w.run(t0 + secs(5));
        let est = w
            .when(a, |e| {
                matches!(e, pinc_tests::Ev::Ep(pinc_core::Event::Connected { .. }))
            })
            .unwrap();
        assert!(
            est < t0 + 300 * MS,
            "the direct flight was answered before the first resend"
        );
        let relay_tx: Vec<Time> = w
            .client(a)
            .tx_log
            .iter()
            .filter(|(t, to, _)| *t >= t0 && is_relay_addr(to))
            .map(|(t, _, _)| *t - t0)
            .collect();
        assert!(
            relay_tx
                .first()
                .is_some_and(|t| *t >= 2 * SEC && *t < 2 * SEC + 200 * MS),
            "the relay path joins at 2 s, not before: {relay_tx:?}"
        );
    });
}

#[test]
fn a_dial_to_a_relay_opens_the_carrier_to_that_relay() {
    big(|| {
        let mut w = World::new(92);
        let (_r0, rs0) = w.relay(1, relay_ip(10));
        let (r1, rs1) = w.relay(2, relay_ip(11));
        let a = w.client_public(&client_spec(0xa1, priv_addr(1), &[rs0, rs1]));
        w.run(secs(4));
        let up = |w: &World| {
            w.notices(a)
                .iter()
                .any(|(_, n)| matches!(n, pinc_connect::client::Notice::CarrierUp(1)))
        };
        assert!(!up(&w), "the carrier to the second relay is not open before the dial");
        let hub = w.relay_node(r1).id();
        w.sim.command(
            secs(4),
            a,
            Cmd::Dial {
                node: hub,
                hints: vec![rs1.udp.unwrap()],
                role: pinc_core::Role::Hub,
            },
        );
        w.run(secs(8));
        assert!(
            up(&w),
            "the first flight to a relay also goes through its own relay, which opens its carrier"
        );
    });
}

/// Two clients behind NATs; `a` has looked `b` up at 5 s, so it holds a record that lists b's address.
fn looked_up() -> (
    World,
    pinc_sim::NodeId,
    pinc_sim::NodeId,
    pinc_sim::NodeId,
    pinc_crypto::NodeId,
) {
    let mut w = World::new(91);
    let (r, rs) = w.relay(1, relay_ip(10));
    let nat_a = w.nat(pinc_sim::NatKind::FullCone, ext(1), 120 * SEC, 7200 * SEC);
    let nat_b = w.nat(pinc_sim::NatKind::FullCone, ext(2), 120 * SEC, 7200 * SEC);
    let a = w.client_behind(&client_spec(0xa1, priv_addr(1), &[rs]), nat_a);
    let b = w.client_behind(&client_spec(0xb1, priv_addr(2), &[rs]), nat_b);
    w.run(secs(5));
    let id = w.sim.node(b).client().host.me;
    w.sim.command(secs(5), a, Cmd::Lookup(id));
    w.run(secs(7));
    let found = w.client(a).conn.found(&id).expect("the lookup found b");
    assert!(found.addrs().next().is_some(), "the record lists an address");
    (w, a, b, r, id)
}

/// For each first-flight sized datagram of `a` in `[from, from + span)`, in time order: whether it went through a relay.
fn dial_flights(w: &World, a: pinc_sim::NodeId, from: Time, span: Time) -> Vec<bool> {
    w.client(a)
        .tx_log
        .iter()
        .filter(|(t, _, len)| *t >= from && *t < from + span && *len >= 1000)
        .map(|(_, r, _)| is_relay_addr(r))
        .collect()
}

#[test]
fn a_dial_with_a_record_older_than_its_time_looks_the_peer_up_and_goes_through_the_relay() {
    big(|| {
        let (mut w, a, b, r, _) = looked_up();
        let before = w.relay_node(r).relay.stats().lookups;
        w.run(secs(45));
        w.dial(secs(45), a, b, vec![]);
        w.run(secs(45) + 200 * MS);
        assert!(
            w.relay_node(r).relay.stats().lookups > before,
            "the peer is looked up again"
        );
        w.run(secs(46));
        let f = dial_flights(&w, a, secs(45), SEC);
        assert_eq!(
            f.first(),
            Some(&true),
            "the first flight goes through the home relay: {f:?}"
        );
        assert!(
            f.iter().any(|r| !*r),
            "the answer brings the address and a flight goes there: {f:?}"
        );
    });
}

#[test]
fn a_dial_with_a_record_within_its_time_does_not_look_the_peer_up() {
    big(|| {
        let (mut w, a, b, r, _) = looked_up();
        let before = w.relay_node(r).relay.stats().lookups;
        w.run(secs(20));
        w.dial(secs(20), a, b, vec![]);
        w.run(secs(20) + 200 * MS);
        assert_eq!(
            w.relay_node(r).relay.stats().lookups,
            before,
            "no lookup within the time"
        );
        let f = dial_flights(&w, a, secs(20), 200 * MS);
        assert!(
            f.iter().any(|r| !*r),
            "the first flight goes to the cached address: {f:?}"
        );
    });
}

#[test]
fn a_dial_to_a_hub_does_not_fly_through_our_home_relay() {
    big(|| {
        let mut w = World::new(93);
        let (_r0, rs0) = w.relay(1, relay_ip(10));
        let (_r1, rs1) = w.relay(2, relay_ip(11));
        let a = w.client_public(&client_spec(0xa1, priv_addr(1), &[rs0, rs1]));
        w.run(secs(8));
        let home = w.client(a).conn.home().expect("a home relay");
        let hub = if home == 0 { rs1 } else { rs0 };
        let hub_slot = usize::from(home == 0);
        let t0 = secs(8);
        w.sim.command(
            t0,
            a,
            Cmd::Dial {
                node: hub.id,
                hints: vec![],
                role: pinc_core::Role::Hub,
            },
        );
        w.run(t0 + secs(2));
        let slots: Vec<usize> = w
            .client(a)
            .tx_log
            .iter()
            .filter(|(t, r, len)| *t >= t0 && *len >= 1000 && is_relay_addr(r))
            .filter_map(|(_, r, _)| relay_parts(r).map(|p| usize::from(p.0)))
            .collect();
        assert!(!slots.is_empty(), "the dial flew");
        assert!(
            slots.iter().all(|s| *s == hub_slot),
            "only the hub's own relay path, never the home relay {home}: {slots:?}"
        );
    });
}

#[test]
fn a_dial_that_waits_for_a_lookup_with_no_home_yet_flies_when_the_answer_arrives() {
    big(|| {
        let mut w = World::new(94);
        let (_r, rs) = w.relay(1, relay_ip(10));
        let b = w.client_public(&client_spec(0xb1, priv_addr(2), &[rs]));
        let mut spec = client_spec(0xa1, priv_addr(1), &[rs]);
        spec.start = secs(5);
        let a = w.client_public(&spec);
        w.run(secs(5) + MS);
        assert!(w.client(a).conn.home().is_none(), "no home relay yet");
        w.dial(secs(5) + MS, a, b, vec![]);
        w.run(secs(9));
        let first = w
            .client(a)
            .tx_log
            .iter()
            .find(|(t, _, len)| *t > secs(5) && *len >= 1000)
            .map(|(t, _, _)| *t)
            .expect("a first flight");
        assert!(
            first >= secs(5) + 5 * MS,
            "the first flight waited for the answer to the lookup: {} us after the dial",
            (first - secs(5) - MS) / 1000
        );
        assert!(w.connected(a).is_some(), "{}", w.dump(a));
    });
}

/// A dial to a peer that went quiet while the direct path between the two died (pinc#743): the dial probes its
/// session first, and the probe's lapse still flies the connectivity client's relay candidates, so the dial connects
/// over the relay. The probing id answers the client's `Stats` and keeps its `FlightPaths`.
#[test]
fn a_dial_to_a_quiet_peer_whose_direct_path_died_connects_over_its_relay() {
    big(|| {
        let mut w = World::new(743);
        let (r, rs) = w.relay(1, relay_ip(10));
        let (sa, sb) = (priv_addr(1), priv_addr(2));
        let a = w.client_public(&client_spec(0xa1, sa, &[rs]));
        let b = w.client_public(&client_spec(0xb1, sb, &[rs]));
        w.dial(secs(2), a, b, vec![sb]);
        w.run(secs(8));
        let root = w.connected(a).expect("the first dial connected");
        // The direct path between a and b dies, both ways, and never comes back. Nothing of b reaches a for 24 s (b
        // would otherwise move its session to the relay path and be heard there), then the relay path of a is open
        // again.
        w.sim.link_change(secs(8), b, a, LinkChange::Blocked(true));
        w.sim.link_change(secs(8), a, b, LinkChange::Blocked(true));
        w.sim.link_change(secs(8), r, a, LinkChange::Blocked(true));
        w.sim.link_change(secs(32), r, a, LinkChange::Blocked(false));
        w.run(secs(33));
        let st = w.client(a).session_stats(root).expect("the root session ended");
        assert!(st.established, "the root session ended before the dial");
        assert!(
            secs(33).saturating_sub(st.heard_any) >= secs(20),
            "the root was heard {} ns ago: the dial would ride it, not probe it",
            secs(33).saturating_sub(st.heard_any)
        );
        let connected = |w: &World| -> Vec<pinc_core::SessionId> {
            w.sim
                .events(a)
                .iter()
                .filter_map(|(_, e)| match e {
                    Ev::Ep(pinc_core::Event::Connected { session, .. }) => Some(*session),
                    _ => None,
                })
                .collect()
        };
        let before = connected(&w).len();
        w.dial(secs(33), a, b, vec![sb]);
        w.run(secs(43));
        // The dial reports connected at once (its access answer is cached): it must still be up ten seconds later,
        // which only a handshake the peer answered is.
        let second = *connected(&w)
            .get(before)
            .unwrap_or_else(|| panic!("the second dial never connected: {}", w.dump(a)));
        let up = w.client(a).session_stats(second).is_some_and(|st| st.established);
        let sent: Vec<_> = w
            .client(a)
            .tx_log
            .iter()
            .filter(|(t, _, _)| *t >= secs(33))
            .map(|(t, to, n)| (t / MS, *to, *n))
            .collect();
        assert!(
            up,
            "the second dial's handshake was never answered, sent {sent:?}: {}",
            w.dump(a)
        );
    });
}

/// A node with an IPv4 interface dials a peer whose record lists an IPv6 address first (pinc#804): the dial takes the
/// first candidate the node can route to, the relay path, and its first flight leaves once on it.
#[test]
fn a_dial_whose_first_address_is_unroutable_takes_the_next_candidate_and_flies_once() {
    big(|| {
        let mut w = World::new(804);
        let (_, rs) = w.relay(1, relay_ip(10));
        let a = w.client_public(&client_spec(0xa1, priv_addr(1), &[rs]));
        let b = w.client_public(&client_spec(0xb1, priv_addr(2), &[rs]));
        w.run(secs(2));
        let v6: SocketAddr = "[2001:db8::2]:4433".parse().unwrap();
        w.dial(secs(2), a, b, vec![v6]);
        w.run(secs(8));
        assert!(
            w.connected(a).is_some(),
            "the dial failed with no route to the first address\n{}",
            w.dump(a)
        );
        let f = flights(&w, a, secs(2), secs(2) + 10 * MS);
        assert!(
            f.len() == 1 && f[0].1,
            "the flight leaves once, on the relay path: {f:?}"
        );
    });
}
