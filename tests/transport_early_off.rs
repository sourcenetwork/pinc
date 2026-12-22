//! Early data is opt-in on both sides. A client that did not turn it on resumes in one round trip and holds its data
//! until the server answered; a server that did not drops the early packets it is sent and takes their data once, under
//! the session's own keys. The last test shows the reason: with early data on, a first flight that was held back and
//! delivered later brings its data a second time, on a session of its own.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::cast_possible_truncation
)]

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use pinc_crypto::IdentityAlg;
use pinc_security::{ClientTickets, Ticket};
use pinc_tests::*;
use pinc_transport::conn::{Config, Drop, PathId};
use pinc_transport::packet::LongType;

pinc_tests::install_counting_allocator!();

/// The link's delay each way.
const ONE_WAY: u64 = 25 * MS;
/// The first resend of a dialing side that knows no round trip.
const FIRST_RESEND: u64 = 500 * MS;
const REQUEST: &[u8] = b"pay once";

/// A world whose client and server take part in 0-RTT or not, after a first session left a ticket.
fn world(client: bool, server: bool) -> (World, Ticket) {
    let mut w = World::new(IdentityAlg::Ed25519);
    w.cfg.early_data = server;
    let mut cfg = w.cfg;
    cfg.early_data = client;
    w.client_cfg = Some(cfg);
    let ticket = first_session(&mut w).take(&w.rp.id.node_id(), ALPN, T0).unwrap();
    (w, ticket)
}

/// What a request written before a resumed dial did.
struct Ran {
    /// When the request was whole at the server, from the start of the dial.
    at_server: u64,
    /// The 0-RTT packets the client sent.
    early_sent: usize,
    /// The datagrams the server refused because it holds no key for what they carry.
    refused: usize,
    /// The early packets the server kept for keys that may still come.
    held: u64,
}

/// Resume with a request already written. `overtaken` delivers the Hello after what the client sent right behind it.
fn resumed_request(client: bool, server: bool, overtaken: bool) -> Ran {
    let (mut w, ticket) = world(client, server);
    let (mut sa, mut sb) = (Store::new(true), Store::new(false));
    let a = w.client(&mut sa, Some(ticket), ClientTickets::new());
    let b = w.server(&mut sb);
    let mut link = Link::new(81, Params::new(ONE_WAY));
    if overtaken {
        link.route(PathId(1)).ab.delay_index(1, 5 * MS);
    }
    let mut net = Net::new(a, b, link, &mut w.stores);
    let early_sent = Rc::new(Cell::new(0));
    let count = Rc::clone(&early_sent);
    net.on_tx = Some(Box::new(move |is_client, d, _| {
        let early = long_types(d).iter().filter(|t| **t == LongType::ZeroRtt).count();
        assert!(is_client || early == 0, "a server sends no 0-RTT packet");
        count.set(count.get() + early);
    }));
    // More than the first datagram holds, so early packets follow the Hello in datagrams of their own too.
    let request = pattern(3000, 8);
    let id = net.a.conn.open_bi().unwrap();
    net.a.conn.write(id, &request).unwrap();
    net.a.conn.finish(id).unwrap();
    let t0 = net.now;
    assert!(net.run(t0 + 10 * SEC, |n| n.b.fin.contains(&id)), "{:?}", net.rx_drops);
    let at_server = net.now - t0;
    // Everything still on its way arrives: a second copy must not be read again.
    net.run(net.now + 2 * SEC, |_| false);
    assert_eq!(net.b.read[&id], request, "the server reads the request once");
    assert!(net.a.saw(|r| *r == Rec::Connected(true)) && net.b.saw(|r| *r == Rec::Connected(true)));
    assert_eq!((net.a.closed(), net.b.closed()), (None, None));
    assert_eq!(
        net.a.conn.recovery().bytes_in_flight(),
        0,
        "everything was acknowledged"
    );
    Ran {
        at_server,
        early_sent: early_sent.get(),
        refused: net
            .rx_drops
            .iter()
            .filter(|d| **d == (false, Drop::Undecryptable))
            .count(),
        held: net.b.conn.stats().early_buffered,
    }
}

#[test]
fn a_connection_takes_no_early_data_unless_told_to() {
    assert!(!Config::new().early_data);
    assert!(!Config::default().early_data);
}

#[test]
fn a_client_with_early_data_off_resumes_and_holds_its_data_until_the_answer() {
    big_stack(|| {
        for server in [false, true] {
            let ran = resumed_request(false, server, false);
            assert_eq!(ran.early_sent, 0, "a 0-RTT packet left the client");
            assert_eq!(ran.refused, 0);
            // The Hello, the Reply, the data: one round trip more than early data takes.
            assert_eq!(ran.at_server, 3 * ONE_WAY);
        }
        let on = resumed_request(true, true, false);
        assert!(on.early_sent > 0);
        assert_eq!((on.at_server, on.refused), (ONE_WAY, 0));
    });
}

#[test]
fn a_server_with_early_data_off_drops_early_packets_and_reads_their_data_once() {
    big_stack(|| {
        for overtaken in [false, true] {
            let ran = resumed_request(true, false, overtaken);
            assert!(ran.early_sent > 0);
            assert!(ran.refused > 0, "the early packets were not refused");
            assert_eq!(ran.held, 0, "the server kept packets it can never open");
            assert!(
                ran.at_server > 2 * ONE_WAY,
                "early data was read before the handshake ended"
            );
            assert!(
                ran.at_server < FIRST_RESEND,
                "the data waited {} ms to go again",
                ran.at_server / MS
            );
        }
    });
}

/// A resumed dial to a server that restarted, so it does not know the ticket, and that admits one stream at a time
/// now. With early data off nothing was promised to the client, so what it opened before the answer keeps to the
/// limits of the answer.
#[test]
fn streams_opened_before_the_answer_keep_to_the_limits_the_server_has_now() {
    big_stack(|| {
        let (w, ticket) = world(false, false);
        assert!(ticket.peer_credit().max_streams > 1);
        let mut restarted = World::new(IdentityAlg::Ed25519);
        restarted.cfg.credit.max_streams = 1;
        let (mut sa, mut sb) = (Store::new(true), Store::new(false));
        let a = w.client(&mut sa, Some(ticket), ClientTickets::new());
        let b = restarted.server(&mut sb);
        let link = Link::new(84, Params::new(ONE_WAY));
        let mut net = Net::new(a, b, link, &mut restarted.stores);
        let ids: Vec<u64> = (0..3)
            .map(|_| {
                let id = net.a.conn.open_uni().unwrap();
                net.a.conn.write(id, REQUEST).unwrap();
                net.a.conn.finish(id).unwrap();
                id
            })
            .collect();
        let t0 = net.now;
        net.run(t0 + 10 * SEC, |n| ids.iter().all(|id| n.b.fin.contains(id)));
        assert_eq!((net.a.closed(), net.b.closed()), (None, None));
        assert!(net.a.saw(|r| *r == Rec::Connected(false)), "a full handshake");
        for id in &ids {
            assert_eq!(net.b.read.get(id).map(Vec::as_slice), Some(REQUEST), "stream {id}");
        }
    });
}

/// The first flight of a resumed dial is held back by the network, the client dials again without a ticket and sends
/// the request over that session, and then the held flight arrives. Returns how many sessions read the request.
fn held_back_flight(early: bool) -> usize {
    let (mut w, ticket) = world(early, early);
    let held = Rc::new(RefCell::new(Vec::<Vec<u8>>::new()));
    {
        let (mut sa, mut sb) = (Store::new(true), Store::new(false));
        let a = w.client(&mut sa, Some(ticket), ClientTickets::new());
        let b = w.server(&mut sb);
        let mut link = Link::new(82, Params::new(ONE_WAY));
        link.route(PathId(1)).ab.drop_next(u32::MAX);
        let mut net = Net::new(a, b, link, &mut w.stores);
        let id = net.a.conn.open_bi().unwrap();
        net.a.conn.write(id, REQUEST).unwrap();
        net.a.conn.finish(id).unwrap();
        let rec = Rc::clone(&held);
        net.on_tx = Some(Box::new(move |_, d, now| {
            if now == T0 {
                rec.borrow_mut().push(d.to_vec());
            }
        }));
        net.run(net.now + 100 * MS, |_| false);
    }
    let mut read = 0;
    {
        // The client dialed again: a full handshake and the same request.
        let (mut sa, mut sb) = (Store::new(true), Store::new(false));
        let mut net = setup(&mut w, &mut sa, &mut sb, Link::new(83, Params::new(ONE_WAY)));
        assert!(net.connect(net.now + 5 * SEC));
        let id = net.a.conn.open_bi().unwrap();
        net.a.conn.write(id, REQUEST).unwrap();
        net.a.conn.finish(id).unwrap();
        assert!(net.run(net.now + 5 * SEC, |n| n.b.fin.contains(&id)));
        read += usize::from(net.b.read[&id] == REQUEST);
    }
    // The held flight reaches the server, which still holds its ticket: a new session starts.
    let mut sb = Store::new(false);
    let mut b = w.server(&mut sb);
    let at = T0 + 10 * SEC;
    assert!(!held.borrow().is_empty());
    for mut d in held.take() {
        let _ = b.with_lent(at, |c, env, l| {
            c.handle_datagram_with(env, l, &mut w.stores, PathId(2), &mut d)
        });
    }
    b.service(at);
    assert!(
        b.saw(|r| *r == Rec::Connected(true)),
        "the held Hello redeems its ticket"
    );
    read + b.read.values().filter(|r| r.as_slice() == REQUEST).count()
}

#[test]
fn a_held_back_first_flight_brings_its_data_a_second_time_only_with_early_data_on() {
    big_stack(|| {
        assert_eq!(held_back_flight(true), 2, "early data can be delivered twice");
        assert_eq!(
            held_back_flight(false),
            1,
            "with early data off the held flight carries none"
        );
    });
}
