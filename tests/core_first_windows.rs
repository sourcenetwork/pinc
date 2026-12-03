//! The budget of first windows (pinc#427): a responder answers a burst of first flights only as fast as the initial
//! windows its dialers send behind their Finish fit its socket's receive buffer, so no Finish of the burst is dropped
//! and no dialer waits for the 999 ms Finish resend. Each dialer is a node of its own, as in the `many` bench, and the
//! responder reads its socket at 1 Gbit/s from a buffer of 106,496 bytes: Linux's stock 212,992, at the kernel's charge
//! of about twice a datagram's bytes.
#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

use pinc_core::{EndpointConfig, FIRST_WINDOWS, NodeStats, Role, first_windows_for};
use pinc_crypto::identity::IdentityAlg;
use pinc_tests::*;
use pinc_transport::packet::{LongHeader, LongType};
use pinc_wire::Reader;

/// Slots per node: the responder holds every dialer's session.
const K: usize = 40;
/// Dialers in the burst.
const N: usize = 32;
/// Bytes each dialer uploads, as the bench's `many 1000 65536`.
const EACH: usize = 65_536;
/// Linux's stock socket receive buffer, and the bytes of datagrams it holds.
const RMEM: u64 = 212_992;
const HOLDS: usize = (RMEM / 2) as usize;
/// How fast the responder's host reads its socket, and how fast each dialer's link sends.
const READ_BPS: u64 = 1_000_000_000;
const LINK_BPS: u64 = 10_000_000_000;
/// The time between two dials: the responder's first flights arrive spread, as a retry token admits a burst, so the
/// windows of the dialers answered first are in its socket when the Finishes of the later ones arrive.
const SPACING: u64 = 100_000;

/// The message type of a datagram whose first packet is a long Handshake packet that starts a message; 0 for any other.
fn kind_of(buf: &[u8]) -> u8 {
    let Ok((h, hlen)) = LongHeader::parse(buf) else {
        return 0;
    };
    if h.ty != LongType::Handshake {
        return 0;
    }
    let Some(body) = hlen.checked_add(h.body_len).and_then(|e| buf.get(hlen..e)) else {
        return 0;
    };
    let mut r = Reader::new(body);
    let (Ok(total), Ok(off)) = (r.read_varint(), r.read_varint()) else {
        return 0;
    };
    if off != 0 || total == 0 {
        return 0;
    }
    r.read_bytes(r.remaining())
        .ok()
        .and_then(|d| d.first().copied())
        .unwrap_or_default()
}

/// What a burst did.
#[derive(Debug)]
struct Burst {
    /// When the last upload was read whole, from the dials; `None` when one never was by the deadline.
    done: Option<u64>,
    /// Datagrams the responder's socket dropped, and those among them that carried a Finish.
    dropped: usize,
    finishes_dropped: usize,
    /// The most bytes the socket held at once.
    #[allow(dead_code, reason = "read in the failure output")]
    peak: usize,
    /// First flights and Finishes the dialers sent, resends included.
    initials: usize,
    finishes: usize,
    stats: NodeStats,
    /// Every datagram sent, from the dials: when, from whom, how long.
    tape: Vec<(u64, std::net::SocketAddr, usize)>,
}

/// `n` dialers, each a node of its own, dial the responder [`SPACING`] apart and upload [`EACH`] bytes each; the
/// responder's budget of first windows is `budget` (0: off).
fn burst(n: usize, budget: u64, delay: u64) -> Burst {
    let mut net = CoreNet::<K>::new_k(delay);
    let addr = std::net::SocketAddr::from(([10, 0, 0, 200], 4433));
    net.nodes.push(TNode::<K>::build_cfg(
        200,
        addr,
        net.now,
        (IdentityAlg::Ed25519, 1500, false, None, 0),
        |c: &mut EndpointConfig| c.first_windows = budget,
    ));
    let b = 0;
    for tag in 1..=n {
        let d = net.add_k(u8::try_from(tag).unwrap());
        net.nodes[d].write_on_connect = Some(vec![7; EACH]);
    }
    net.capture = true;
    net.rate = Some(RateLimit::new(LINK_BPS, 100_000));
    net.rcvbuf = Some(RecvBuf::new(addr, HOLDS, READ_BPS));
    let (peer, t0) = (net.nodes[b].node, net.now);
    for d in 1..=n {
        let now = net.now;
        net.nodes[d].connect(now, peer, ALPN_A, addr, Role::Other).unwrap();
        net.run_for(SPACING);
    }
    let all_read = |net: &mut CoreNet<K>| {
        let wrote: usize = net.nodes[1..].iter().flat_map(|d| d.wrote.iter().map(|w| w.2)).sum();
        let sessions = net.nodes[1..].iter().filter(|d| !d.wrote.is_empty()).count();
        let read: usize = net.nodes[b].read.values().map(Vec::len).sum();
        sessions == n && read >= wrote
    };
    let done = net.run(t0 + 10 * SEC_NS, all_read).then(|| net.now - t0);
    let rb = net.rcvbuf.take().unwrap();
    let finishes_dropped = rb.dropped.iter().filter(|d| kind_of(&d.2) == 5).count();
    let from_dialers = net.captured.iter().filter(|c| c.1 == addr);
    let (initials, finishes) = from_dialers.fold((0, 0), |(i, f), c| match kind_of(&c.2) {
        1 | 2 => (i + 1, f),
        5 => (i, f + 1),
        _ => (i, f),
    });
    let tape = net.tapped.iter().map(|t| (t.0 - t0, t.1, t.3)).collect();
    Burst {
        done,
        dropped: rb.dropped.len(),
        finishes_dropped,
        peak: rb.peak,
        initials,
        finishes,
        stats: net.nodes[b].ep.node_stats(),
        tape,
    }
}

/// With the budget, the burst's Finishes all arrive: nothing a dialer sent is dropped, every dialer sends its first
/// flight and its Finish once (a held answer waits in the responder; the dialer resends nothing), and the last upload
/// is read within 100 ms of the dials, where a lost Finish alone would cost 999 ms.
#[test]
fn a_burst_within_the_budget_loses_no_finish() {
    big_stack(|| {
        let b = burst(N, first_windows_for(RMEM), MS_NS / 20);
        eprintln!("budget {}: {b:?}", first_windows_for(RMEM));
        assert_eq!((b.finishes_dropped, b.dropped), (0, 0), "{b:?}");
        assert_eq!((b.initials, b.finishes), (N, N), "a dialer resent: {b:?}");
        assert!(
            b.stats.first_window_held > 0,
            "the burst never filled the budget: {b:?}"
        );
        assert!(b.done.is_some_and(|d| d < 100 * MS_NS), "{b:?}");
        assert_eq!(b.stats.first_window_bytes, 0, "a reservation outlived the burst: {b:?}");
    });
}

/// The same burst with the budget off: the windows of the dialers answered first fill the socket and the Finishes
/// behind them are dropped, so their dialers wait for the Finish resend.
#[test]
fn the_same_burst_without_the_budget_loses_finishes() {
    big_stack(|| {
        let b = burst(N, 0, MS_NS / 20);
        eprintln!("no budget: {b:?}");
        assert!(b.finishes_dropped > 0, "{b:?}");
        assert!(b.done.is_none_or(|d| d > 400 * MS_NS), "{b:?}");
    });
}

/// A dialer alone is answered at once and its session runs as with no budget: the same datagrams at the same times.
#[test]
fn a_dialer_alone_is_never_held() {
    big_stack(|| {
        let tapes: Vec<_> = [FIRST_WINDOWS, 0, 1]
            .into_iter()
            .map(|budget| {
                let b = burst(1, budget, 5 * MS_NS);
                assert_eq!(b.stats.first_window_held, 0, "budget {budget}: {b:?}");
                (b.done, b.tape, b.initials, b.finishes, b.dropped)
            })
            .collect();
        assert_eq!(tapes[0], tapes[1], "the default budget changed a session alone");
        assert_eq!(tapes[2], tapes[1], "a budget below one window changed a session alone");
    });
}

/// A budget of one window: one answer goes at a time and the others wait in the list, all of the burst at its peak, and
/// every one is given: every upload is read and no dialer resends its first flight or its Finish.
#[test]
fn a_full_list_of_held_answers_drops_none() {
    big_stack(|| {
        let n = N;
        let b = burst(n, 1, MS_NS / 20);
        eprintln!("full: {b:?}");
        assert!(b.done.is_some_and(|d| d < 999 * MS_NS), "{b:?}");
        assert!(
            b.stats.first_window_held >= (n / 2) as u64,
            "the list never filled: {b:?}"
        );
        assert_eq!((b.finishes_dropped, b.initials, b.finishes), (0, n, n), "{b:?}");
    });
}
