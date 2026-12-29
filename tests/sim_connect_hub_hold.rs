//! A hub session keeps its direct path to the hub for as long as the keepalive holds it (pinc#802).
//!
//! Both members know the hub's UDP address only, behind symmetric NATs, and the hub's relay path is a standby path of
//! each hub session, pinged beside the direct one.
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
    a: NodeId,
    b: NodeId,
    ha: SessionId,
    hb: SessionId,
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
    Members { w, a, b, ha, hb }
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
