//! A burst of dialers past the half-open cap over a WAN-like path: every dialer the cap refuses gets a retry token and
//! comes back behind it, and the sessions behind tokens past the cap are admitted at a pace (`rx.rs` `token_pace`: as
//! many per round trip of the node as `pace_windows` holds initial windows) instead of all at once. One
//! the pace or the token bound holds back waits in the token queue and is served as they allow, so no dialer waits for
//! its own resend timer. Each dialer is a node of its own, as in the `many` bench; the responder's host keeps an accept
//! room of [`ROOM`] places (the cap is half of it, the token bound a quarter) and reads every `Incoming` at once. The
//! dialers reach the responder through one shaper ([`RATE`], a queue of [`SHAPER_QUEUE`] datagrams), 25 ms each way.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

use pinc_core::{EndpointConfig, Event, FIRST_RESEND, NodeStats, Role, TraceEvent, first_windows_for};
use pinc_crypto::identity::IdentityAlg;
use pinc_tests::*;
use pinc_transport::recovery::INITIAL_CWND;

/// Slots per node: the responder holds every dialer's session.
const K: usize = 40;
/// Dialers in the burst: as many as the responder's table of connection ids (`CD`) holds the sessions of, once all are
/// open.
const N: usize = 32;
/// The responder's accept room: a half-open cap of 8 and a token bound of 4. Without the budget of first windows the
/// sessions under the cap finish their handshake within a round trip, so a cap this small is what keeps it full when
/// the dialers come back behind their tokens.
const ROOM: usize = 16;
/// Bytes each dialer uploads, as the bench's `many 500 65536`.
const EACH: usize = 65_536;
/// Linux's stock socket receive buffer: a pace of two initial windows.
const RMEM: u64 = 212_992;
const PACE: usize = (first_windows_for(RMEM) / INITIAL_CWND) as usize;
/// The shaper in front of the responder, and the datagrams its queue holds.
const RATE: u64 = 100_000_000;
const SHAPER_QUEUE: usize = 1000;
/// One way of the path.
const DELAY: u64 = 25 * MS_NS;

/// What a burst did.
#[derive(Debug)]
struct Burst {
    /// When the last upload was read whole, from the dials; `None` when one never was by the deadline.
    done: Option<u64>,
    /// When each dialer connected, from the dials.
    connected: Vec<u64>,
    /// Datagrams the shaper dropped.
    shaper_drops: usize,
    stats: NodeStats,
    /// When each flight behind a token was admitted past the cap, from the dials.
    paced: Vec<u64>,
}

/// [`N`] dialers, each a node of its own, dial the responder at once and upload [`EACH`] bytes each.
fn burst() -> Burst {
    let mut net = CoreNet::<K>::new_k(DELAY);
    let addr = std::net::SocketAddr::from(([10, 0, 1, 255], 4433));
    net.nodes.push(TNode::<K>::build_cfg(
        255,
        addr,
        net.now,
        (IdentityAlg::Ed25519, 1500, false, None, 0),
        |c: &mut EndpointConfig| c.pace_windows = first_windows_for(RMEM),
    ));
    let b = 0;
    net.nodes[b].ep.set_backlog_room(ROOM);
    for tag in 1..=N {
        let d = net.add_k(u8::try_from(tag).unwrap());
        net.nodes[d].write_on_connect = Some(vec![7; EACH]);
    }
    net.rate = Some(RateLimit::new(RATE, SHAPER_QUEUE).with_shared_to(addr));
    let (peer, t0) = (net.nodes[b].node, net.now);
    for d in net.nodes.iter_mut().skip(1).take(N) {
        d.connect(t0, peer, ALPN_A, addr, Role::Other).unwrap();
    }
    let (mut taken, mut paced) = (0, Vec::new());
    let all_read = |net: &mut CoreNet<K>| {
        while let Some(r) = net.nodes[b].ep.poll_trace() {
            if let TraceEvent::HalfOpen {
                admitted: 1, resume: 2, ..
            } = r.event
            {
                paced.push(r.t - t0);
            }
        }
        // The host reads every Incoming at once and keeps no place for it: the room stays whole.
        let incoming: Vec<_> = net.nodes[b].events[taken..]
            .iter()
            .filter_map(|(_, e)| match e {
                Event::Incoming { session, .. } => Some(*session),
                _ => None,
            })
            .collect();
        taken = net.nodes[b].events.len();
        for s in incoming {
            let _ = net.nodes[b].ep.session_taken(s);
        }
        let wrote: usize = net.nodes[1..].iter().flat_map(|d| d.wrote.iter().map(|w| w.2)).sum();
        let sessions = net.nodes[1..].iter().filter(|d| !d.wrote.is_empty()).count();
        let read: usize = net.nodes[b].read.values().map(Vec::len).sum();
        sessions == N && read >= wrote
    };
    let done = net.run(t0 + 10 * SEC_NS, all_read).then(|| net.now - t0);
    let connected = net.nodes[1..]
        .iter()
        .filter_map(|d| {
            d.events
                .iter()
                .find(|(_, e)| matches!(e, Event::Connected { .. }))
                .map(|(t, _)| t - t0)
        })
        .collect();
    Burst {
        done,
        connected,
        shaper_drops: net.rate.as_ref().map_or(0, |r| r.drops),
        stats: net.nodes[b].ep.node_stats(),
        paced,
    }
}

/// The burst fills the cap, so most dialers come back behind a token and many find the token bound full or the pace
/// spent: the token admissions past the cap are spread, at most [`PACE`] in any round trip, where without the pace the
/// whole bound comes in within a few milliseconds. Every dialer waits in the queue rather than being refused, and
/// connects before its first resend timer would have fired.
#[test]
fn a_burst_past_the_token_bound_is_admitted_at_the_pace() {
    big_stack(|| {
        let b = burst();
        let s = &b.stats;
        eprintln!(
            "done {:?} ms, drops {}, token admitted {} queued {} served {} refused {}, past the cap at {:?} ms",
            b.done.map(|d| d / MS_NS),
            b.shaper_drops,
            s.token_admitted,
            s.token_queued,
            s.token_served,
            s.token_refused,
            b.paced.iter().map(|t| t / MS_NS).collect::<Vec<_>>()
        );
        assert!(b.done.is_some(), "an upload was never read: {b:?}");
        assert!(
            s.token_queued > 0 && s.token_served == s.token_queued && s.token_refused == 0,
            "a dialer behind a token was refused or never served: {s:?}"
        );
        assert!(!b.paced.is_empty(), "no token flight came past the cap: {b:?}");
        let most = b
            .paced
            .iter()
            .map(|t| b.paced.iter().filter(|u| (*t..*t + 2 * DELAY).contains(*u)).count())
            .max()
            .unwrap_or(0);
        assert!(
            most <= PACE,
            "{most} token admissions in one round trip, past a pace of {PACE}: {b:?}"
        );
        assert_eq!(b.connected.len(), N, "a dialer never connected: {b:?}");
        let last = b.connected.iter().max().copied().unwrap_or(u64::MAX);
        assert!(
            last < FIRST_RESEND,
            "a dialer connected {} ms after its dial: it waited for its resend timer: {b:?}",
            last / MS_NS
        );
    });
}
