//! The key roll of a real connection: its two messages travel in halves, a lost half is sent again, a late copy of a
//! request of a settled roll changes nothing, and the memory of a roll is held only while it is under way. Each test
//! drives two connections datagram by datagram (loss, delay and repetition are steps of the test) and reads what the
//! key layer did through the `trace` feature of `pinc-transport`.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::too_many_lines,
    clippy::similar_names,
    unreachable_pub
)]

use pinc_crypto::{Drbg, IdentityAlg, Software};
use pinc_security::keyroll::{MAX_KEY_AGE_NS, REQUEST_LEN, request_id};
use pinc_security::{Env, Rekey, Roll, RollMessage};
use pinc_tests::*;
use pinc_transport::conn::{CloseReason, KeyEvent, Note, PathId, Slot, code};
use pinc_transport::frame::Frame;
use pinc_wire::Writer;

/// A settled connection whose keys roll after `after` packets, and its stream ids (A to B, B to A).
fn connected<'a>(w: &'a mut World, sa: &'a mut Store, sb: &'a mut Store, after: u64) -> (Pair<'a>, u64, u64) {
    w.cfg.key_update_after = after;
    let mut net = setup(w, sa, sb, Link::new(1, Params::new(MS)));
    assert!(net.connect(net.now + 10 * SEC), "{:?}", net.rx_drops);
    let mut pair = Pair::from_net(net);
    let (ia, ib) = (pair.a.conn.open_bi().unwrap(), pair.b.conn.open_bi().unwrap());
    pair.settle();
    pair.events.clear();
    pair.pool.clear();
    (pair, ia, ib)
}

/// The halves of the request, or of the answer, that node `a` sealed after event `from`, with their datagrams.
fn sent(pair: &Pair<'_>, from: usize, a: bool, answer: bool) -> Vec<(Note, usize)> {
    pair.events[from..]
        .iter()
        .filter_map(|l| match &l.ev {
            KeyEvent::Sent { rekey: Some(r), .. } if l.a == a && r.message.answer == answer => {
                Some((*r, l.dgram.unwrap()))
            }
            _ => None,
        })
        .collect()
}

/// The datagrams of the two halves of the message `sent` found, in order, after checking that there is just one.
fn halves(found: &[(Note, usize)]) -> (RollMessage, [usize; 2]) {
    let [(first, d0), (second, d1)] = found else {
        panic!("not two halves: {found:?}")
    };
    assert_eq!(first.message, second.message);
    assert!(!first.second && second.second, "the first half, then the second");
    assert_ne!(d0, d1, "a packet carries one half");
    (first.message, [*d0, *d1])
}

/// Write on a stream of node `a` until it sealed a request, building (not delivering) its packets; returns the
/// indices of the datagrams built, the request and the datagrams of its halves.
fn until_request(pair: &mut Pair<'_>, a: bool, stream: u64) -> (Vec<usize>, RollMessage, [usize; 2]) {
    let data = pattern(1100, 5);
    let mut built = Vec::new();
    for _ in 0..40 {
        let _ = pair.node(a).conn.write(stream, &data);
        built.extend(pair.pump(a));
        let found = sent(pair, 0, a, false);
        if !found.is_empty() {
            let (request, dgrams) = halves(&found);
            return (built, request, dgrams);
        }
    }
    panic!("no request after 40 writes")
}

/// Move to the probe timeout of the request `a` has out until it goes out again; returns the datagrams of its halves.
fn until_resent(pair: &mut Pair<'_>, a: bool) -> (RollMessage, [usize; 2]) {
    let from = pair.events.len();
    for _ in 0..8 {
        let due = pair.node(a).conn.rekey_deadline().expect("the request is pending");
        pair.now = pair.now.max(due);
        pair.fire_timers(a);
        pair.pump(a);
        let found = sent(pair, from, a, false);
        if found.len() >= 2 {
            return halves(&found[..2]);
        }
    }
    panic!("the request did not go out again")
}

/// The REKEY halves node `a` received after event `from`, and the key each arrived under.
fn received(pair: &Pair<'_>, from: usize, a: bool) -> Vec<(Note, Option<Slot>)> {
    pair.events[from..]
        .iter()
        .filter_map(|l| match &l.ev {
            KeyEvent::Received {
                rekey: Some(r), slot, ..
            } if l.a == a => Some((*r, *slot)),
            _ => None,
        })
        .collect()
}

fn updates(pair: &Pair<'_>) -> (u64, u64) {
    (pair.a.conn.stats().key_updates, pair.b.conn.stats().key_updates)
}

/// The chunks each connection's pool has out.
fn chunks(pair: &Pair<'_>) -> (usize, usize) {
    (pair.a.conn.pool().used_chunks(), pair.b.conn.pool().used_chunks())
}

#[test]
fn a_repeated_request_is_answered_again_while_the_keys_are_staged() {
    big_stack(|| {
        let mut w = World::new(IdentityAlg::Ed25519);
        let (mut sa, mut sb) = (Store::new(true), Store::new(false));
        let (mut pair, ia, _) = connected(&mut w, &mut sa, &mut sb, 8);
        let (built, req, _) = until_request(&mut pair, true, ia);
        // The request reaches B, which stages the new keys and answers; the answer is lost.
        pair.deliver_all(&built);
        pair.pump(false);
        let (answer, _) = halves(&sent(&pair, 0, false, true));
        assert_eq!(answer.id, req.id);
        assert!(
            pair.b.conn.trace_keys().unwrap().next.is_some(),
            "B staged the new keys"
        );
        // A sends the request again after a probe timeout. B receives one half of the repeat in a new packet: no time
        // has passed at B, so only the repeat can make it answer again, and one half is enough.
        for half in 0..2 {
            let (repeat, dgrams) = until_resent(&mut pair, true);
            assert_eq!(repeat, req);
            let before = pair.events.len();
            pair.deliver(dgrams[half]);
            pair.pump(false);
            let (resent, _) = halves(&sent(&pair, before, false, true));
            assert_eq!(resent, answer, "the same answer goes out again");
        }
        // The answer arrives and the roll completes on both sides.
        pair.settle();
        assert_eq!(updates(&pair), (1, 1));
    });
}

#[test]
fn halves_complete_a_roll_in_any_order_and_a_lost_half_is_sent_again() {
    big_stack(|| {
        let mut w = World::new(IdentityAlg::Ed25519);
        let (mut sa, mut sb) = (Store::new(true), Store::new(false));
        let (mut pair, ia, _) = connected(&mut w, &mut sa, &mut sb, 8);
        let (built, req, [first, second]) = until_request(&mut pair, true, ia);
        let rest: Vec<usize> = built.into_iter().filter(|i| *i != first && *i != second).collect();
        pair.deliver_all(&rest);
        let before = chunks(&pair).1;
        // The second half alone, twice, does nothing; the first is lost.
        pair.deliver(second);
        pair.deliver(second);
        assert!(pair.b.conn.trace_keys().unwrap().next.is_none(), "half a request");
        pair.pump(false);
        assert!(sent(&pair, 0, false, true).is_empty(), "B answers no half request");
        assert_eq!(chunks(&pair).1, before + 1, "B holds the half in one chunk");
        // The request goes out again whole. Its first half completes the one B has.
        let (repeat, [again, _]) = until_resent(&mut pair, true);
        assert_eq!(repeat, req);
        let from = pair.events.len();
        pair.deliver(again);
        assert_eq!(received(&pair, from, false).last().map(|(n, _)| n.whole), Some(true));
        assert!(pair.b.conn.trace_keys().unwrap().next.is_some());
        // The answer's halves arrive in the wrong order.
        pair.pump(false);
        let (_, [first, second]) = halves(&sent(&pair, from, false, true));
        pair.deliver(second);
        assert!(!pair.a.conn.trace_keys().unwrap().idle, "half an answer");
        pair.deliver(first);
        assert!(pair.a.conn.trace_keys().unwrap().idle, "the answer is whole");
        pair.settle();
        assert_eq!(updates(&pair), (1, 1));
    });
}

#[test]
fn an_answer_with_a_lost_half_goes_out_again() {
    big_stack(|| {
        for lost in 0..2 {
            let mut w = World::new(IdentityAlg::Ed25519);
            let (mut sa, mut sb) = (Store::new(true), Store::new(false));
            let (mut pair, ia, ib) = connected(&mut w, &mut sa, &mut sb, 8);
            let (built, _, _) = until_request(&mut pair, true, ia);
            pair.deliver_all(&built);
            // B sends the answer and data after it, so that A's acknowledgments show the hole.
            let data = pattern(1100, 7);
            let mut from_b = pair.pump(false);
            for _ in 0..4 {
                let _ = pair.b.conn.write(ib, &data);
                from_b.extend(pair.pump(false));
            }
            let (answer, dgrams) = halves(&sent(&pair, 0, false, true));
            let from = pair.events.len();
            from_b.retain(|i| *i != dgrams[lost]);
            pair.deliver_all(&from_b);
            assert!(!pair.a.conn.trace_keys().unwrap().idle, "half an answer");
            pair.settle();
            let (again, _) = halves(&sent(&pair, from, false, true)[..2]);
            assert_eq!(again, answer, "both halves of the same answer");
            // A packet of B under the new keys moves A's receiving side too.
            let _ = pair.b.conn.write(ib, &data);
            pair.settle();
            assert_eq!(updates(&pair), (1, 1));
        }
    });
}

/// Hand node `a` a packet with one REKEY frame, as if the peer had sealed it.
fn inject(pair: &mut Pair<'_>, a: bool, pn: u64, half: Rekey<'_>) {
    let (mut buf, now) = ([0u8; 1200], pair.now);
    let mut w = Writer::new(&mut buf);
    Frame::Rekey(half).write(&mut w).unwrap();
    let n = w.written().len();
    let path = PathId(if a { 1 } else { 2 });
    let _ = pair
        .node(a)
        .with_lent(now, |c, env, l| c.inject_payload(env, l, path, now, pn, &buf[..n]));
    assert!(!pair.node(a).conn.is_closed());
}

/// A request with a real identifier whose public body is a pattern.
fn pattern_request(fill: u8) -> (RollMessage, [u8; REQUEST_LEN]) {
    let body = [fill; REQUEST_LEN];
    let request = RollMessage {
        answer: false,
        id: request_id(&body),
        switch_pn: 0,
    };
    (request, body)
}

#[test]
fn halves_of_two_requests_never_make_one() {
    big_stack(|| {
        let mut w = World::new(IdentityAlg::Ed25519);
        let (mut sa, mut sb) = (Store::new(true), Store::new(false));
        let (mut pair, _, _) = connected(&mut w, &mut sa, &mut sb, u64::MAX);
        let two = [pattern_request(1), pattern_request(2)];
        let mixed = [(1, true), (0, false), (1, true), (0, false), (1, true)];
        for (pn, (which, second)) in mixed.into_iter().enumerate() {
            let (request, body) = &two[which];
            inject(&mut pair, false, 5000 + pn as u64, request.half(second, body).unwrap());
            let view = pair.b.conn.trace_keys().unwrap();
            assert!(view.next.is_none() && view.last.is_none(), "B answered a mix of two");
        }
        // The half left over does not spoil the next request: its own two halves make it whole at once.
        let mut body = [0u8; REQUEST_LEN];
        let request = Roll::new(true)
            .start(
                &mut Env {
                    provider: &Software,
                    now: 0,
                    drbg: &mut Drbg::new(&[7u8; 32]),
                },
                &mut body,
            )
            .unwrap();
        for second in [false, true] {
            inject(
                &mut pair,
                false,
                6000 + u64::from(second),
                request.half(second, &body).unwrap(),
            );
        }
        assert_eq!(pair.b.conn.trace_keys().unwrap().last.map(|m| m.id), Some(request.id));
    });
}

#[test]
fn a_half_of_no_use_does_not_take_the_place_of_the_answer() {
    big_stack(|| {
        let mut w = World::new(IdentityAlg::Ed25519);
        let (mut sa, mut sb) = (Store::new(true), Store::new(false));
        let (mut pair, ia, _) = connected(&mut w, &mut sa, &mut sb, 8);
        let (built, _, _) = until_request(&mut pair, true, ia);
        pair.deliver_all(&built);
        pair.pump(false);
        let (_, dgrams) = halves(&sent(&pair, 0, false, true));
        // Between the halves of the answer come one of a request A ignores and one of an answer to another request.
        let (request, body) = pattern_request(1);
        let answer = RollMessage {
            answer: true,
            ..request
        };
        pair.deliver(dgrams[0]);
        inject(&mut pair, true, 5000, request.half(false, &body).unwrap());
        inject(&mut pair, true, 5001, answer.half(false, &body).unwrap());
        assert!(!pair.a.conn.trace_keys().unwrap().idle, "half an answer");
        pair.deliver(dgrams[1]);
        assert!(pair.a.conn.trace_keys().unwrap().idle, "the answer completed A's roll");
    });
}

#[test]
fn the_messages_of_a_roll_without_ml_kem_close_the_connection() {
    big_stack(|| {
        for kind in [0u8, 1] {
            let mut w = World::new(IdentityAlg::Ed25519);
            let (mut sa, mut sb) = (Store::new(true), Store::new(false));
            let (mut pair, _, _) = connected(&mut w, &mut sa, &mut sb, u64::MAX);
            let now = pair.now;
            // The earlier layout: kind, share, and in an answer the echo and the switch number.
            let mut old = vec![0x3d, kind];
            old.extend([9; 32]);
            if kind == 1 {
                old.extend([3; 8]);
                old.push(5);
            }
            let _ = pair
                .b
                .with_lent(now, |c, env, l| c.inject_payload(env, l, PathId(2), now, 5000, &old));
            pair.b.service(now);
            // B ends with an error at once, and not by a timeout.
            let reason = CloseReason::Violation {
                error: code::FRAME_ENCODING,
            };
            assert!(
                pair.b.log.contains(&Rec::Closed(reason)),
                "kind {kind}: {:?}",
                pair.b.log
            );
        }
    });
}

#[test]
fn an_idle_connection_rolls_at_ten_minutes_in_small_packets_and_keeps_no_memory() {
    big_stack(|| {
        let mut w = World::new(IdentityAlg::Ed25519);
        let (mut sa, mut sb) = (Store::new(true), Store::new(false));
        let (mut pair, ia, _) = connected(&mut w, &mut sa, &mut sb, u64::MAX);
        // The stream keeps the chunk its last bytes are in.
        let _ = pair.a.conn.write(ia, b"x");
        pair.settle();
        let idle = chunks(&pair);
        // One small write every 30 seconds keeps the connection open.
        let start = pair.now;
        while pair.now < start + MAX_KEY_AGE_NS + 60 * SEC {
            pair.now += 30 * SEC;
            pair.fire_timers(true);
            pair.fire_timers(false);
            let _ = pair.a.conn.write(ia, b"x");
            pair.settle();
        }
        assert_eq!(updates(&pair), (1, 1));
        let found = [sent(&pair, 0, true, false), sent(&pair, 0, false, false)].concat();
        let answers = [sent(&pair, 0, false, true), sent(&pair, 0, true, true)].concat();
        assert!(found.len() >= 2 && answers.len() >= 2);
        for (note, d) in found.iter().chain(&answers) {
            let len = pair.pool[*d].bytes.len();
            assert!((560..=1200).contains(&len), "{note:?} in {len} bytes");
        }
        assert_eq!(chunks(&pair), idle, "the roll gave its chunk back");
    });
}

#[test]
fn a_connection_that_closes_in_the_middle_of_a_roll_gives_the_memory_back() {
    big_stack(|| {
        let mut w = World::new(IdentityAlg::Ed25519);
        let (mut sa, mut sb) = (Store::new(true), Store::new(false));
        let (mut pair, ia, _) = connected(&mut w, &mut sa, &mut sb, 8);
        // A has a request out, and B holds half of it.
        let (built, _, dgrams) = until_request(&mut pair, true, ia);
        let first: Vec<usize> = built.into_iter().filter(|i| *i != dgrams[1]).collect();
        pair.deliver_all(&first);
        assert!(pair.a.conn.rekey_deadline().is_some(), "the request is out");
        let now = pair.now;
        for a in [true, false] {
            pair.node(a).with_lent(now, |c, env, l| c.close(env, l, 0));
            pair.fire_timers(a);
            assert!(pair.node(a).conn.is_closed());
        }
        assert_eq!(chunks(&pair), (0, 0));
    });
}

#[test]
fn a_repeat_of_a_settled_request_is_not_answered() {
    big_stack(|| {
        let mut w = World::new(IdentityAlg::Ed25519);
        let (mut sa, mut sb) = (Store::new(true), Store::new(false));
        let (mut pair, ia, ib) = connected(&mut w, &mut sa, &mut sb, 8);
        let (built, request, _) = until_request(&mut pair, true, ia);
        pair.deliver_all(&built);
        let answer = pair.pump(false);
        pair.deliver_all(&answer);
        let first = pair.pump(true);
        pair.deliver_all(&first);
        let _ = pair.b.conn.write(ib, b"x");
        assert_eq!(pair.b.conn.stats().key_updates, 1, "B moved to the new keys");
        // A half that names the same request again, under the new keys: B gave the answer's body back.
        let (_, body) = pattern_request(1);
        for second in [false, true] {
            inject(
                &mut pair,
                false,
                5000 + u64::from(second),
                request.half(second, &body).unwrap(),
            );
            assert!(
                pair.b.conn.trace_keys().unwrap().out.is_none(),
                "B queued an answer it does not hold"
            );
        }
    });
}

#[test]
fn a_roll_waits_for_a_chunk_when_the_pool_has_none() {
    big_stack(|| {
        let mut w = World::new(IdentityAlg::Ed25519);
        let (mut sa, mut sb) = (Store::with_chunks(true, 12), Store::new(false));
        let (mut pair, ia, _) = connected(&mut w, &mut sa, &mut sb, 8);
        // A's writes fill its pool, and nothing arrives at B that would let A drop them.
        let data = pattern(16 * 1024, 3);
        while pair.a.conn.pool().available_chunks() > 0 {
            assert!(pair.a.conn.write(ia, &data).unwrap() > 0, "the pool did not fill");
        }
        let built = pair.pump(true);
        assert!(built.len() > 8, "A sealed more packets than the roll allows");
        pair.pump(true);
        assert!(pair.a.conn.trace_keys().unwrap().idle, "no roll without a chunk");
        assert_eq!(sent(&pair, 0, true, false).len(), 0);
        // Once the data is acknowledged there is room, and the roll goes ahead.
        pair.deliver_all(&built);
        pair.settle();
        let (ours, theirs) = updates(&pair);
        assert!(ours >= 1 && theirs >= 1, "the roll never happened");
        assert!(!pair.a.conn.is_closed() && !pair.b.conn.is_closed());
    });
}

#[test]
fn a_late_copy_of_the_request_that_lost_a_collision_is_ignored() {
    big_stack(|| {
        let mut w = World::new(IdentityAlg::Ed25519);
        let (mut sa, mut sb) = (Store::new(true), Store::new(false));
        let (mut pair, ia, ib) = connected(&mut w, &mut sa, &mut sb, 8);
        // Both sides ask at once: A (the dialer) and B (the acceptor) each build their request.
        let (from_a, _, _) = until_request(&mut pair, true, ia);
        let (from_b, loser, late) = until_request(&mut pair, false, ib);
        assert!(late.iter().all(|i| from_b.contains(i)));
        // B receives A's request: it drops its own and answers. B's request packets stay on the network.
        pair.deliver_all(&from_a);
        let answered = pair.pump(false);
        let b_new: Vec<usize> = answered.into_iter().filter(|i| !from_b.contains(i)).collect();
        assert!(!sent(&pair, 0, false, true).is_empty(), "B answered");
        // The answer completes A's roll; both sides move to the new keys.
        pair.deliver_all(&b_new);
        for _ in 0..8 {
            let mut sent = pair.pump(true);
            sent.extend(pair.pump(false).into_iter().filter(|i| !late.contains(i)));
            pair.deliver_all(&sent);
        }
        assert_eq!(updates(&pair), (1, 1), "the first roll completed");
        assert!(
            pair.a.conn.trace_keys().unwrap().prev.is_some(),
            "A still holds the old key"
        );
        // The late copy of B's request arrives at A within the hold: it is ignored.
        let before = pair.events.len();
        pair.deliver_all(&late);
        let seen = received(&pair, before, true);
        assert_eq!(seen.len(), 2, "A processed both packets");
        for (note, slot) in seen {
            assert_eq!((note.message, note.whole, slot), (loser, false, Some(Slot::Previous)));
        }
        let view = pair.a.conn.trace_keys().unwrap();
        assert!(view.next.is_none() && view.staged_send.is_none(), "A staged nothing");
        assert!(view.out.is_none(), "A queued no answer");
        // A further roll is still possible.
        let data = pattern(1100, 6);
        for _ in 0..60 {
            if updates(&pair) == (2, 2) {
                break;
            }
            for (a, id) in [(true, ia), (false, ib)] {
                let _ = pair.node(a).conn.write(id, &data);
            }
            pair.settle();
        }
        assert_eq!(updates(&pair), (2, 2), "the next roll completes");
    });
}
