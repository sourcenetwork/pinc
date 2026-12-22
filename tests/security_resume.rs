//! Resumption with 0-RTT: single use, expiry, fallback, tampering, the bounded stores and allocation.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::cast_possible_truncation,
    clippy::too_many_lines,
    clippy::many_single_char_names,
    clippy::trivially_copy_pass_by_ref,
    clippy::range_plus_one,
    clippy::assert_is_empty,
    clippy::needless_pass_by_value,
    clippy::similar_names,
    clippy::items_after_statements,
    unreachable_pub
)]

use pinc_crypto::{Aead, IdentityAlg, NodeId, Provider, Secret, Software, Transcript, expand, extract};
use pinc_security::ids::aead_tag;
use pinc_security::labels;
use pinc_security::message::{Initial, MAX_MESSAGE_LEN, PrekeyField, ResumeHello, ResumeReply};
use pinc_security::tickets::{DEFAULT_TICKET_LIFETIME_S, MAX_BATCH, MAX_EXPORT_ENTRY_LEN};
use pinc_security::{
    ClientTickets, ConnId, CreditRecord, Env, Event, Failure, Output, PacketKey, ResponderStores, ServerTickets,
    TicketBatch, TicketEntry,
};

use pinc_wire::Writer;

mod sec_common;
use sec_common::{ALPN, ALPN_B, Tamper, World, assert_data_flows, assert_same_keys, big_stack};

pinc_tests::install_counting_allocator!();

const NS: u64 = 1_000_000_000;
const LIFETIME_NS: u64 = DEFAULT_TICKET_LIFETIME_S as u64 * NS;

fn world() -> World {
    World::new(IdentityAlg::Ed25519, IdentityAlg::Ed25519, false, false)
}

fn resume(w: &mut World) -> sec_common::Outcome {
    let dial = w.dial();
    let mut i = w.initiator_with(dial, ALPN, false, true);
    let mut r = w.responder();
    w.run(&mut i, &mut r, None)
}

#[test]
fn resumption_with_0rtt_keys() {
    big_stack(|| {
        for aes in [false, true] {
            let mut w = World::new(IdentityAlg::Ed25519, IdentityAlg::Ed25519, aes, aes);
            let first = w.full();
            let out = resume(&mut w);
            assert!(out.both_established(), "{:?} {:?}", out.i_errs, out.r_errs);
            assert_eq!(out.types(), vec![6, 7]);
            let (i, r) = (out.i_est().unwrap(), out.r_est().unwrap());
            assert!(i.resumed && r.resumed);
            assert_same_keys(i, r);
            assert_eq!(i.peer, w.rp.id.node_id());
            assert_eq!(r.peer, w.ip.id.node_id());
            let want = if aes { Aead::Aes128Gcm } else { Aead::ChaCha20Poly1305 };
            assert_eq!(i.traffic.aead, want);
            assert_ne!(i.traffic.send, first.i_est().unwrap().traffic.send, "fresh keys");
            assert_data_flows(&w.i_prov, &w.r_prov, i, r);
            // The 0-RTT keys agree, and 0-RTT data flows from the initiator to the responder.
            let (ie, re) = (out.i_early().unwrap(), out.r_early().unwrap());
            assert_eq!(ie.aead, re.aead);
            assert_eq!(ie.secret, re.secret);
            assert_ne!(ie.secret, i.traffic.send);
            let mut tx = PacketKey::from_secret(&w.i_prov, ie.aead, &ie.secret).unwrap();
            let mut rx = PacketKey::from_secret(&w.r_prov, re.aead, &re.secret).unwrap();
            let mut data = *b"early data goes first";
            let tag = tx.seal(&w.i_prov, 0, b"hdr", &mut data).unwrap();
            rx.open(&w.r_prov, 0, b"hdr", &mut data, &tag).unwrap();
            assert_eq!(&data, b"early data goes first");
            // The initiator gets its early keys right after the Hello; the responder is established in the same step.
            assert!(matches!(out.i_events[0], Event::EarlyKeys(_)));
            assert!(matches!(out.r_events[0], Event::EarlyKeys(_)));
            assert!(matches!(out.r_events[1], Event::Established(_)));
            // New tickets come in the reply and resume again.
            assert_eq!(i.tickets.entries().len(), 1);
            assert_eq!(i.tickets, r.tickets);
            w.client.accept_batch(i, &i.tickets, w.now);
            let again = resume(&mut w);
            assert!(again.both_established());
            assert_eq!(again.types(), vec![6, 7]);
        }
    });
}

/// The early keys exist only on a side that turned early data on; the resumption completes in the same two messages
/// whichever sides did, and both sides hold the same session keys.
#[test]
fn a_side_with_early_data_off_makes_no_early_keys() {
    big_stack(|| {
        for (i_on, r_on) in [(false, false), (false, true), (true, false), (true, true)] {
            let mut w = world();
            (w.i_early_data, w.r_early_data) = (i_on, r_on);
            w.full();
            let out = resume(&mut w);
            assert!(out.both_established(), "{:?} {:?}", out.i_errs, out.r_errs);
            assert_eq!(out.types(), vec![6, 7]);
            assert_eq!((out.i_early().is_some(), out.r_early().is_some()), (i_on, r_on));
            let (i, r) = (out.i_est().unwrap(), out.r_est().unwrap());
            assert!(i.resumed && r.resumed);
            assert_same_keys(i, r);
            assert_data_flows(&w.i_prov, &w.r_prov, i, r);
        }
    });
}

#[test]
fn nothing_is_resent_after_a_resumption_completed() {
    big_stack(|| {
        let mut w = world();
        w.full();
        let dial = w.dial();
        let mut i = w.initiator_with(dial, ALPN, false, true);
        let mut r = w.responder();
        let out = w.run(&mut i, &mut r, None);
        assert!(out.both_established());
        let mut env = Env {
            provider: &w.i_prov,
            now: w.now,
            drbg: &mut w.i_drbg,
        };
        i.retransmit(&mut env).unwrap();
        r.retransmit();
        assert!(i.poll_output().is_none());
        assert!(r.poll_output().is_none());
    });
}

#[test]
fn a_replayed_hello_is_rejected() {
    big_stack(|| {
        let mut w = world();
        w.full();
        let out = resume(&mut w);
        assert!(out.both_established());
        let hello = out.msgs[0].clone();
        assert_eq!(hello[0], 6);
        let mut r = w.responder();
        let mut env = Env {
            provider: &w.r_prov,
            now: w.now,
            drbg: &mut w.r_drbg,
        };
        r.handle(&mut env, &mut w.stores, &hello).unwrap();
        let Some(Output::Send { data, .. }) = r.poll_output() else {
            panic!("no reject")
        };
        assert_eq!(data[0], 8, "the ticket is gone: reject");
        assert_eq!(data.len(), 17);
        assert!(r.poll_output().is_none(), "nothing is established on a replay");
    });
}

#[test]
fn a_ticket_expires_at_the_responder() {
    big_stack(|| {
        let mut w = world();
        w.full();
        let dial = w.dial();
        let mut i = w.initiator_with(dial, ALPN, false, true);
        let mut r = w.responder();
        w.now += LIFETIME_NS + 1;
        let out = w.run(&mut i, &mut r, None);
        assert_eq!(out.types(), vec![6, 8, 1, 4, 5], "reject, then a full handshake");
        assert!(matches!(out.i_events[0], Event::EarlyKeys(_)));
        assert!(matches!(out.i_events[1], Event::ResumeRejected));
        assert!(out.both_established());
        assert!(!out.i_est().unwrap().resumed);
        assert_eq!(
            w.stores.tickets.len(),
            1,
            "the expired ticket was dropped and a new one issued"
        );
    });
}

#[test]
fn a_ticket_is_valid_through_its_expiry_instant() {
    big_stack(|| {
        let mut w = world();
        w.full();
        let dial = w.dial();
        let mut i = w.initiator_with(dial, ALPN, false, true);
        let mut r = w.responder();
        w.now += LIFETIME_NS;
        let out = w.run(&mut i, &mut r, None);
        assert_eq!(out.types(), vec![6, 7]);
        assert!(out.i_est().unwrap().resumed);
    });
}

#[test]
fn an_expired_ticket_is_not_used_by_the_initiator() {
    big_stack(|| {
        let mut w = world();
        w.full();
        w.now += LIFETIME_NS + 1;
        let dial = w.dial();
        let mut i = w.initiator_with(dial, ALPN, false, true);
        let Some(Output::Send { data, .. }) = i.poll_output() else {
            panic!()
        };
        assert_eq!(data[0], 1, "a full Initial");
        assert!(w.client.is_empty(), "the expired ticket was dropped");
    });
}

#[test]
fn a_restarted_responder_makes_the_initiator_fall_back() {
    big_stack(|| {
        let mut w = world();
        w.full();
        w.stores = ResponderStores::default();
        let out = resume(&mut w);
        assert_eq!(out.types(), vec![6, 8, 1, 4, 5]);
        assert!(out.both_established());
        assert_same_keys(out.i_est().unwrap(), out.r_est().unwrap());
    });
}

#[test]
fn a_wrong_binder_does_not_burn_the_ticket() {
    big_stack(|| {
        let mut w = world();
        w.full();
        let dial = w.dial();
        let mut i = w.initiator_with(dial, ALPN, false, true);
        let mut r = w.responder();
        let t = Tamper::flip(0, HELLO_LEN - 6 - 16);
        let out = w.run(&mut i, &mut r, Some(&t));
        assert!(out.i_est().is_none_or(|e| !e.resumed));
        assert!(out.r_est().is_none_or(|e| !e.resumed));
        let hello = out.msgs[0].clone();
        // The server still holds the ticket: the genuine Hello resumes.
        let mut r = w.responder();
        let mut env = Env {
            provider: &w.r_prov,
            now: w.now,
            drbg: &mut w.r_drbg,
        };
        r.handle(&mut env, &mut w.stores, &hello).unwrap();
        let Some(Output::Send { data, .. }) = r.poll_output() else {
            panic!("no reply")
        };
        assert_eq!(data[0], 7);
    });
}

#[test]
fn a_ticket_is_bound_to_its_alpn() {
    big_stack(|| {
        let mut w = world();
        w.full();
        let dial = w.dial();
        // The client store hands out nothing for another ALPN.
        assert!(w.client.take(&dial, ALPN_B, w.now).is_none());
        // And a Hello for another ALPN, built from the genuine ticket, is rejected.
        let mut i = w.initiator_with(dial, ALPN, false, true);
        let mut r = w.responder();
        let t = Tamper::custom(0, |m| {
            // ALPN "pinc/1" -> "pinc/2" inside the Hello.
            let at = m.windows(6).position(|x| x == ALPN).unwrap();
            m[at..at + 6].copy_from_slice(ALPN_B);
        });
        let out = w.run(&mut i, &mut r, Some(&t));
        assert!(out.r_est().is_none_or(|e| !e.resumed));
        assert!(out.i_est().is_none_or(|e| !e.resumed));
    });
}

/// The length of the Hellos of these tests: type, version, two connection ids, ALPN, AEAD, ticket id, X25519 and ML-KEM
/// public values, binder, credit record.
const HELLO_LEN: usize = 1 + 1 + 17 + 9 + 7 + 1 + 16 + 32 + 1184 + 32 + 6;
/// The length of a Reply with one ticket: type, connection id, X25519 public value, ML-KEM ciphertext, ticket count,
/// ticket, credit record, confirmation tag.
const REPLY_LEN: usize = 1 + 9 + 32 + 1088 + 1 + 20 + 6 + 32;

/// A fresh world with `n` tickets in the server store and the last of them in the client store.
fn stocked(n: usize) -> World {
    let mut w = world();
    let out = w.full();
    w.mint_tickets(&out, n);
    w
}

/// Resume with the message `t` alters, from a fresh ticket of the session `first` established.
fn resume_altered(w: &mut World, first: &sec_common::Outcome, t: &Tamper) -> sec_common::Outcome {
    w.mint_tickets(first, 1);
    let dial = w.dial();
    let mut i = w.initiator_with(dial, ALPN, false, true);
    let mut r = w.responder();
    let out = w.run(&mut i, &mut r, Some(t));
    assert_eq!(out.msgs[0][0], 6, "the dial had no ticket");
    out
}

#[test]
fn tampering_with_the_hello_never_resumes() {
    big_stack(|| {
        let mut w = world();
        let first = w.full();
        for byte in 0..HELLO_LEN {
            let out = resume_altered(&mut w, &first, &Tamper::flip(0, byte));
            assert_eq!(out.msgs[0].len(), HELLO_LEN);
            assert!(out.r_est().is_none_or(|e| !e.resumed), "hello byte {byte}");
            assert!(out.i_est().is_none_or(|e| !e.resumed), "hello byte {byte}");
        }
        for cut in 0..HELLO_LEN {
            let out = resume_altered(&mut w, &first, &Tamper::truncate(0, cut));
            assert!(!out.both_established(), "hello cut {cut}");
        }
        let out = resume_altered(&mut w, &first, &Tamper::extend(0));
        assert!(!out.both_established());
    });
}

#[test]
fn tampering_with_the_resume_reply_never_establishes_the_initiator() {
    big_stack(|| {
        let mut w = world();
        let first = w.full();
        for byte in 0..REPLY_LEN {
            let out = resume_altered(&mut w, &first, &Tamper::flip(1, byte));
            assert_eq!(out.msgs[1].len(), REPLY_LEN);
            assert!(out.i_est().is_none(), "reply byte {byte}");
        }
        for cut in 0..REPLY_LEN {
            let out = resume_altered(&mut w, &first, &Tamper::truncate(1, cut));
            assert!(out.i_est().is_none(), "reply cut {cut}");
        }
        let out = resume_altered(&mut w, &first, &Tamper::extend(1));
        assert!(out.i_est().is_none());
    });
}

/// The three secrets a resumption's session keys come from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Input {
    Psk,
    MlKem,
    X25519,
}

/// The Reply a responder that holds the ticket's `psk` gives `hello`, computed here step by step from the primitives,
/// with the input `spoilt` replaced by zeros.
fn answer_by_hand(hello: &[u8], psk: &[u8; 32], spoilt: Option<Input>) -> Vec<u8> {
    let p = Software;
    let h = ResumeHello::parse(hello).unwrap();
    let secret = p.x25519_secret(&[0x46; 32]);
    let e = p.x25519_public(&secret);
    let (ct, ss_k) = p
        .kem_encapsulate(&p.kem_encaps_key(h.ek).unwrap(), &[0x47; 32])
        .unwrap();
    let ct = p.kem_ciphertext_bytes(&ct);
    let ss_x = p.x25519_dh(&secret, &h.e).unwrap();
    let pick = |input: Input, v: &[u8; 32]| if spoilt == Some(input) { [0; 32] } else { *v };
    let mut both = [0u8; 64];
    both[..32].copy_from_slice(&pick(Input::MlKem, ss_k.expose()));
    both[32..].copy_from_slice(&pick(Input::X25519, ss_x.expose()));
    let ck0 = Transcript::with_label(labels::CHAIN).snapshot();
    let ck1 = extract(&extract(&ck0, &pick(Input::Psk, psk)), &both);
    let scid = ConnId::new(b"by hand.").unwrap();
    let mut th = Transcript::with_label(labels::RESUME_HANDSHAKE);
    th.absorb("label", labels::RESUME_HANDSHAKE.as_bytes());
    th.absorb("version", &[h.version]);
    th.absorb("alpn", h.alpn);
    th.absorb("dcid", h.dcid.as_bytes());
    th.absorb("scid", h.scid.as_bytes());
    th.absorb("aead", &[aead_tag(h.aead)]);
    th.absorb("tid", &h.tid);
    th.absorb("e", &h.e);
    th.absorb("ek", h.ek);
    th.absorb("credit", &h.credit.encode());
    th.absorb("binder", &h.binder);
    th.absorb("r_scid", scid.as_bytes());
    th.absorb("r_e", &e);
    th.absorb("ct", &ct);
    th.absorb("r_credit", &CreditRecord::NONE.encode());
    let thr = th.snapshot();
    let mut confirm = [0u8; 32];
    expand(&extract(&ck1, &thr), labels::RESUME_CONFIRM, &thr, &mut confirm);
    let tickets = TicketBatch::new();
    let mut bytes = [0u8; 81];
    let n = tickets.encode(&mut bytes).unwrap();
    th.absorb("tickets", &bytes[..n]);
    let mut msg = vec![0u8; MAX_MESSAGE_LEN];
    let mut out = Writer::new(&mut msg);
    ResumeReply {
        scid,
        e,
        ct: &ct,
        tickets,
        credit: CreditRecord::NONE,
        confirm: extract(&confirm, &th.snapshot()),
    }
    .write(&mut out)
    .unwrap();
    out.written().to_vec()
}

/// The session keys come from the ticket's secret, a fresh ML-KEM secret and a fresh X25519 secret, mixed as written
/// down in [`answer_by_hand`]: whoever lacks one of the three, the ticket's holder included, answers no Hello.
#[test]
fn a_resumption_needs_the_ticket_and_both_fresh_secrets() {
    big_stack(|| {
        let mut w = stocked(1);
        // The ticket's key, from the bytes a client store writes down: version, count, algorithm, node, ALPN, ticket id.
        let mut state = [0u8; 256];
        assert!(w.client.export(w.now, 1, &mut state).unwrap() > 0);
        let psk: [u8; 32] = state[2 + 1 + 32 + 7 + 16..][..32].try_into().unwrap();
        let dial = w.dial();
        let mut i = w.initiator_with(dial, ALPN, false, true);
        let Some(Output::Send { data, .. }) = i.poll_output() else {
            panic!("no hello")
        };
        let hello = data.to_vec();
        let mut env = Env {
            provider: &w.i_prov,
            now: w.now,
            drbg: &mut w.i_drbg,
        };
        for spoilt in [Input::Psk, Input::MlKem, Input::X25519] {
            let r = i.handle(&mut env, &answer_by_hand(&hello, &psk, Some(spoilt)));
            assert_eq!(r, Err(Failure::Authentication), "without {spoilt:?}");
        }
        i.handle(&mut env, &answer_by_hand(&hello, &psk, None)).unwrap();
        let opened = std::iter::from_fn(|| {
            i.poll_output()
                .map(|o| matches!(o, Output::Event(Event::Established(_))))
        })
        .any(|established| established);
        assert!(opened, "with all three secrets");
    });
}

/// Each resumption makes both of its public values anew: neither a second Hello nor the prekey shares one with it.
#[test]
fn every_hello_has_public_values_of_its_own() {
    big_stack(|| {
        let mut w = stocked(1);
        let a = resume(&mut w);
        let i = a.i_est().unwrap();
        w.client.accept_batch(i, &i.tickets, w.now);
        let b = resume(&mut w);
        let (x, y) = (
            ResumeHello::parse(&a.msgs[0]).unwrap(),
            ResumeHello::parse(&b.msgs[0]).unwrap(),
        );
        assert_ne!(x.ek, y.ek);
        assert_ne!(x.e, y.e);
        let full = w.full();
        let PrekeyField::Full(prekey) = Initial::parse(&full.msgs[0]).unwrap().prekey else {
            panic!("a first flight without the prekey")
        };
        assert!(x.ek != prekey && y.ek != prekey);
        assert_ne!(
            ResumeReply::parse(&a.msgs[1]).unwrap().ct,
            ResumeReply::parse(&b.msgs[1]).unwrap().ct
        );
    });
}

/// Two nodes that redial again and again do a full handshake once the shorter of their ticket lifetimes has passed
/// since the last one, however many resumptions lie between.
#[test]
fn a_chain_of_resumptions_ends_one_lifetime_after_its_full_handshake() {
    big_stack(|| {
        for (i_life, r_life) in [(86_400, 86_400), (3_600, 86_400), (86_400, 3_600)] {
            let mut w = world();
            (w.i_lifetime_s, w.r_lifetime_s) = (i_life, r_life);
            for _ in 0..2 {
                let first = w.full();
                assert!(!first.i_est().unwrap().resumed);
                let start = w.now;
                let end = start + u64::from(i_life.min(r_life)) * NS;
                let mut resumed = 0;
                loop {
                    w.now += (end - start) / 10;
                    let out = resume(&mut w);
                    assert!(out.both_established());
                    let i = out.i_est().unwrap();
                    if !i.resumed {
                        break;
                    }
                    resumed += 1;
                    for t in i.tickets.entries() {
                        assert!(w.now + u64::from(t.lifetime_s) * NS <= start + u64::from(r_life) * NS);
                    }
                    w.client.accept_batch(i, &i.tickets, w.now);
                }
                assert_eq!(resumed, 10, "the ticket of the last resumption is good through the end");
                assert!(w.now > end);
            }
        }
    });
}

/// The nodes take turns to dial, each with the ticket the other gave it as its dialer, and each time the store that
/// holds the ticket is written down and read back: the chain still ends one lifetime (the shorter) after the full
/// handshake.
#[test]
fn a_chain_that_changes_direction_and_restores_its_tickets_ends_on_time() {
    big_stack(|| {
        for (i_life, r_life) in [(3_600, 86_400), (86_400, 3_600)] {
            let mut w = world();
            (w.i_lifetime_s, w.r_lifetime_s) = (i_life, r_life);
            let mut out = w.full();
            let end = w.now + 3_600 * NS;
            let mut resumed = 0;
            while resumed < 20 {
                let mut env = Env {
                    provider: &w.i_prov,
                    now: w.now,
                    drbg: &mut w.i_drbg,
                };
                let mut issued = ServerTickets::new();
                let batch = issued.issue_batch(&mut env, out.i_est().unwrap(), 1).unwrap();
                let mut kept: ClientTickets<{ sec_common::TK }> = ClientTickets::new();
                kept.accept_batch(out.r_est().unwrap(), &batch, w.now);
                let mut buf = [0u8; 2 + MAX_EXPORT_ENTRY_LEN];
                let n = kept.export(w.now, 1, &mut buf).unwrap();
                w.client = ClientTickets::new();
                w.client.restore(&buf[..n], w.now).unwrap();
                std::mem::swap(&mut w.ip, &mut w.rp);
                std::mem::swap(&mut w.i_prov, &mut w.r_prov);
                std::mem::swap(&mut w.i_drbg, &mut w.r_drbg);
                std::mem::swap(&mut w.i_lifetime_s, &mut w.r_lifetime_s);
                w.stores.tickets = issued;
                w.now += 360 * NS;
                out = resume(&mut w);
                assert!(out.both_established());
                if !out.i_est().unwrap().resumed {
                    break;
                }
                resumed += 1;
            }
            assert_eq!((resumed, w.now), (10, end + 360 * NS));
        }
    });
}

/// A dialer whose ticket lifetime is nothing uses no ticket, one it kept from a time with another setting included.
#[test]
fn a_dialer_without_a_ticket_lifetime_does_not_resume() {
    big_stack(|| {
        let mut w = world();
        w.full();
        w.i_lifetime_s = 0;
        assert!(!resume(&mut w).i_est().unwrap().resumed);
    });
}

/// A peer that hands out tickets for a longer time than this side allows does not stretch the chain: this side's own
/// bound decides how long it keeps them, whichever side dialed.
#[test]
fn a_ticket_never_outlives_the_session_it_came_with() {
    big_stack(|| {
        let mut w = world();
        w.i_lifetime_s = 3_600;
        let out = w.full();
        for (est, life) in [(out.i_est().unwrap(), 3_600), (out.r_est().unwrap(), 86_400)] {
            assert_eq!(est.resume_until, w.now + life * NS);
            let mut batch = TicketBatch::new();
            batch.push(TicketEntry {
                tid: [1; 16],
                lifetime_s: u32::MAX,
            });
            let mut store: ClientTickets<1> = ClientTickets::new();
            store.accept_batch(est, &batch, w.now);
            let t = store.take(&est.peer, ALPN, w.now).unwrap();
            assert_eq!(t.expiry(), est.resume_until);
        }
        // Tickets issued late in the session's time say how much of it is left, and there are none in its last second.
        let r = out.r_est().unwrap();
        let mut store: ServerTickets<4> = ServerTickets::new();
        for (left, want) in [(10 * NS, Some(10)), (2 * NS - 1, Some(1)), (NS - 1, None), (0, None)] {
            let mut env = Env {
                provider: &w.r_prov,
                now: r.resume_until - left,
                drbg: &mut w.r_drbg,
            };
            let batch = store.issue_batch(&mut env, r, 1).unwrap();
            assert_eq!(batch.entries().first().map(|t| t.lifetime_s), want);
        }
    });
}

#[test]
fn a_forged_ticket_batch_in_the_reply_fails_the_confirmation() {
    big_stack(|| {
        let mut w = stocked(4);
        let dial = w.dial();
        let mut i = w.initiator_with(dial, ALPN, false, true);
        let mut r = w.responder();
        // Change the ticket id (the byte after the count).
        let t = Tamper::flip(1, 1 + 9 + 32 + 1088 + 1 + 3);
        let out = w.run(&mut i, &mut r, Some(&t));
        assert!(out.i_dropped_unauthentic());
    });
}

#[test]
fn the_resume_run_allocates_nothing() {
    big_stack(|| {
        let mut w = stocked(2);
        let dial = w.dial();
        let ticket = w.client.take(&dial, ALPN, w.now).unwrap();
        let prekey = {
            let mut env = Env {
                provider: &w.i_prov,
                now: w.now,
                drbg: &mut w.i_drbg,
            };
            w.prekeys.acquire(&mut env).unwrap()
        };
        let mut cfg = pinc_security::ResponderConfig::new(
            w.rp.id,
            pinc_security::ConnId::new(b"respond0").unwrap(),
            pinc_security::AlpnList::new(&[ALPN]).unwrap(),
        );
        cfg.early_data = true;
        let mut hello = vec![0u8; MAX_MESSAGE_LEN];
        let mut reply = vec![0u8; MAX_MESSAGE_LEN];
        let mut env_i = Env {
            provider: &w.i_prov,
            now: w.now,
            drbg: &mut w.i_drbg,
        };
        let mut env_r = Env {
            provider: &w.r_prov,
            now: w.now,
            drbg: &mut w.r_drbg,
        };
        let mut seen = [0u8; 4];
        let stats = pinc_tests::measure(|| {
            let mut i = pinc_security::Initiator::new(
                &mut env_i,
                pinc_security::InitiatorParams {
                    peer: dial,
                    alpn: ALPN,
                    scid: pinc_security::ConnId::new(b"initiat0").unwrap(),
                    identity: &w.ip.id,
                    prekey: &prekey,
                    peer_has_prekey: false,
                    ticket: Some(ticket),
                    ticket_lifetime_s: 86_400,
                    early_data: true,
                    credit: pinc_security::CreditRecord::NONE,
                },
            )
            .unwrap();
            let mut r = pinc_security::Responder::new(cfg);
            let Some(Output::Send { data, .. }) = i.poll_output() else {
                panic!("no hello")
            };
            let n = data.len();
            hello[..n].copy_from_slice(data);
            seen[0] = u8::from(matches!(i.poll_output(), Some(Output::Event(Event::EarlyKeys(_)))));
            r.handle(&mut env_r, &mut w.stores, &hello[..n]).unwrap();
            let Some(Output::Send { data, .. }) = r.poll_output() else {
                panic!("no reply")
            };
            let m = data.len();
            reply[..m].copy_from_slice(data);
            seen[1] = u8::from(matches!(r.poll_output(), Some(Output::Event(Event::EarlyKeys(_)))));
            seen[2] = u8::from(matches!(r.poll_output(), Some(Output::Event(Event::Established(_)))));
            i.handle(&mut env_i, &reply[..m]).unwrap();
            seen[3] = u8::from(matches!(i.poll_output(), Some(Output::Event(Event::Established(_)))));
        });
        assert_eq!(seen, [1, 1, 1, 1]);
        assert_eq!(stats.count(), 0, "{stats:?}");
    });
}

#[test]
fn server_tickets_are_bounded_and_evict_the_oldest() {
    big_stack(|| {
        let mut w = world();
        let out = w.full();
        let r = out.r_est().unwrap();
        let mut env = Env {
            provider: &w.r_prov,
            now: w.now,
            drbg: &mut w.r_drbg,
        };
        let mut store: ServerTickets<3> = ServerTickets::new();
        let a = store.issue_batch(&mut env, r, 4).unwrap();
        assert_eq!(a.entries().len(), MAX_BATCH.min(4));
        assert_eq!(store.len(), 3, "capacity 3 holds at most 3");
        assert_eq!(store.capacity(), 3);
        let zero: ServerTickets<0> = ServerTickets::new();
        let mut zero = zero;
        let none = zero.issue_batch(&mut env, r, 4).unwrap();
        assert!(none.entries().is_empty(), "capacity 0 issues nothing");
        assert!(zero.is_empty());
    });
}

#[test]
fn client_tickets_are_single_use_bounded_and_per_peer() {
    big_stack(|| {
        let mut w = world();
        let out = w.full();
        let (i, mut r) = (out.i_est().unwrap(), out.r_est().unwrap().clone());
        r.resume_until = w.now + 3_600_000_000_000;
        let mut env = Env {
            provider: &w.r_prov,
            now: w.now,
            drbg: &mut w.r_drbg,
        };
        let mut server: ServerTickets<16> = ServerTickets::new();
        let batch = server.issue_batch(&mut env, &r, 4).unwrap();
        assert_eq!(batch.entries().len(), 4);
        let mut client: ClientTickets<2> = ClientTickets::new();
        client.accept_batch(i, &batch, w.now);
        assert_eq!(
            client.len(),
            1,
            "one ticket per peer: the newest of the batch replaces the older"
        );
        let peer = w.rp.id.node_id();
        let t1 = client.take(&peer, ALPN, w.now).unwrap();
        assert_eq!(t1.peer(), &peer);
        assert!(client.is_empty(), "taking removes");
        // The newest replaces: after a batch of four, the kept ticket is the fourth.
        client.accept_batch(i, &batch, w.now);
        let mut single = TicketBatch::new();
        single.push(batch.entries()[3]);
        let mut again: ClientTickets<2> = ClientTickets::new();
        again.accept_batch(i, &single, w.now);
        let (kept, want) = (
            client.take(&peer, ALPN, w.now).unwrap(),
            again.take(&peer, ALPN, w.now).unwrap(),
        );
        assert_eq!(kept.expiry(), want.expiry());
        // Bounded by peers, not tickets: a third peer pushes the oldest peer out.
        let peers: Vec<_> = (0..3u8)
            .map(|n| {
                let mut e = i.clone();
                e.peer = NodeId {
                    alg: IdentityAlg::Ed25519,
                    bytes: [n + 1; 32],
                };
                e
            })
            .collect();
        for e in &peers {
            client.accept_batch(e, &batch, w.now);
        }
        assert_eq!(client.len(), 2);
        assert!(
            client.take(&peers[0].peer, ALPN, w.now).is_none(),
            "the oldest peer was dropped"
        );
        assert!(client.take(&peers[1].peer, ALPN, w.now).is_some());
        client.accept_batch(i, &batch, w.now);
        assert!(client.take(&peer, ALPN, w.now + 3_600_000_000_001).is_none(), "expired");
        assert!(
            client.take(&peers[2].peer, ALPN, w.now + 3_600_000_000_001).is_none(),
            "expired"
        );
        assert!(client.is_empty(), "expired tickets are dropped");
        let mut zero: ClientTickets<0> = ClientTickets::new();
        zero.accept_batch(i, &batch, w.now);
        assert!(zero.take(&peer, ALPN, w.now).is_none());
        // Strict batch parsing.
        let mut bytes = [0u8; 81];
        let n = batch.encode(&mut bytes).unwrap();
        assert_eq!(n, 1 + 4 * 20);
        assert_eq!(TicketBatch::parse(&bytes[..n]).unwrap(), batch);
        assert!(TicketBatch::parse(&bytes[..n - 1]).is_err());
        let mut longer = bytes.to_vec();
        longer.push(0);
        assert!(TicketBatch::parse(&longer).is_err());
        let mut five = bytes;
        five[0] = 5;
        assert!(TicketBatch::parse(&five).is_err());
        assert!(client.accept_bytes(i, &bytes[..n - 1], w.now).is_err());
        assert!(client.is_empty());
        let mut full = TicketBatch::new();
        for _ in 0..MAX_BATCH {
            assert!(full.push(TicketEntry::default()));
        }
        assert!(!full.push(TicketEntry::default()));
        let _ = Secret::new([0u8; 1]);
    });
}

#[test]
fn issued_ticket_ids_never_repeat_a_stored_one() {
    let mut w = world();
    let out = w.full();
    let r = out.r_est().unwrap().clone();
    // A generator replayed from the same seed draws the ids already stored; the store must draw on.
    let mut tickets = ServerTickets::<64>::new();
    let mut seen = std::collections::BTreeSet::new();
    for round in 0..2 {
        let mut drbg = pinc_crypto::Drbg::new(&[0x77; 32]);
        let mut env = Env {
            provider: &w.r_prov,
            now: w.now,
            drbg: &mut drbg,
        };
        let batch = tickets.issue_batch(&mut env, &r, 2);
        if round == 0 {
            for e in batch.unwrap().entries() {
                assert!(seen.insert(e.tid));
            }
        } else {
            for e in batch.unwrap().entries() {
                assert!(seen.insert(e.tid), "an id was issued twice");
            }
        }
    }
    // Once more ids are stored than the attempts allow, the replayed generator is exhausted: a typed error.
    let mut failed = false;
    for _ in 0..8 {
        let mut drbg = pinc_crypto::Drbg::new(&[0x77; 32]);
        let mut env = Env {
            provider: &w.r_prov,
            now: w.now,
            drbg: &mut drbg,
        };
        if let Err(e) = tickets.issue_batch(&mut env, &r, 4) {
            assert_eq!(e, Failure::TicketId);
            failed = true;
            break;
        }
    }
    assert!(failed);
}

#[test]
fn credit_records_are_authenticated_remembered_and_bound_into_resumption() {
    big_stack(|| {
        let mut w = world();
        w.i_credit = CreditRecord::new(1 << 20, 8, 1200);
        w.r_credit = CreditRecord::new(5 << 20, 100, 65_535);
        let first = w.full();
        let (i, r) = (first.i_est().unwrap(), first.r_est().unwrap());
        assert_eq!(i.peer_credit, w.r_credit);
        assert_eq!(r.peer_credit, w.i_credit);
        assert_eq!((i.local_credit, r.local_credit), (w.i_credit, w.r_credit));
        assert_eq!(i.peer_credit.window_bytes(), 5 << 20);
        // Tampering with either side's record in flight breaks the handshake.
        for (msg, from_end) in [(0usize, 1usize), (1, 17)] {
            let mut ini = w.initiator();
            let mut rsp = w.responder();
            let t = sec_common::Tamper::flip(msg, first.msgs[msg].len() - from_end);
            let out = w.run(&mut ini, &mut rsp, Some(&t));
            assert!(!out.both_established(), "message {msg}");
        }
        // A resumption uses the record the ticket remembered and shows both sides.
        let out = resume(&mut w);
        let (i, r) = (out.i_est().unwrap(), out.r_est().unwrap());
        assert!(i.resumed && r.resumed);
        assert_eq!(i.remembered_credit, w.r_credit);
        assert_eq!(r.remembered_credit, w.r_credit);
        assert_eq!(i.peer_credit, w.r_credit);
        assert_eq!(r.peer_credit, w.i_credit);
        // A server that now advertises another record still honours the ticket; the transport sees both the
        // remembered one (the cap on 0-RTT data) and the current one (for the rest).
        let mut w2 = world();
        w2.r_credit = CreditRecord::new(5 << 20, 100, 65_535);
        w2.full();
        w2.r_credit = CreditRecord::new(2 << 20, 50, 65_535);
        let out = resume(&mut w2);
        let (i, r) = (out.i_est().unwrap(), out.r_est().unwrap());
        assert!(i.resumed && r.resumed);
        assert_eq!(i.remembered_credit, CreditRecord::new(5 << 20, 100, 65_535));
        assert_eq!(i.peer_credit, CreditRecord::new(2 << 20, 50, 65_535));
        assert_eq!(r.remembered_credit, i.remembered_credit);
        // The server can see that its limits shrank below what the ticket promised.
        assert!(!r.local_credit.covers(&r.remembered_credit));
        assert!(r.remembered_credit.covers(&r.local_credit));
    });
}

#[test]
fn the_ticket_key_is_bound_to_the_remembered_credit_record() {
    big_stack(|| {
        // A ticket whose psk was derived under one record does not open a session under another: the issuer's
        // store derives the key from its own record, the client from the record the Reply authenticated.
        let mut w = world();
        w.r_credit = CreditRecord::new(1 << 20, 10, 100);
        let first = w.full();
        let (i, r) = (first.i_est().unwrap(), first.r_est().unwrap());
        let mut forged = i.clone();
        forged.peer_credit = CreditRecord::new(8 << 20, 10, 100);
        let mut env = Env {
            provider: &w.r_prov,
            now: w.now,
            drbg: &mut w.r_drbg,
        };
        let batch = w.stores.tickets.issue_batch(&mut env, r, 1).unwrap();
        let mut client: ClientTickets<4> = ClientTickets::new();
        client.accept_batch(&forged, &batch, w.now);
        w.client = ClientTickets::new();
        let dial = w.dial();
        let ticket = client.take(&dial, ALPN, w.now).unwrap();
        let mut ini = {
            let prekey = {
                let mut env = Env {
                    provider: &w.i_prov,
                    now: w.now,
                    drbg: &mut w.i_drbg,
                };
                w.prekeys.acquire(&mut env).unwrap()
            };
            let mut env = Env {
                provider: &w.i_prov,
                now: w.now,
                drbg: &mut w.i_drbg,
            };
            pinc_security::Initiator::new(
                &mut env,
                pinc_security::InitiatorParams {
                    peer: dial,
                    alpn: ALPN,
                    scid: pinc_security::ConnId::new(b"initiat0").unwrap(),
                    identity: &w.ip.id,
                    prekey: &prekey,
                    peer_has_prekey: false,
                    ticket: Some(ticket),
                    ticket_lifetime_s: 86_400,
                    early_data: true,
                    credit: CreditRecord::NONE,
                },
            )
            .unwrap()
        };
        let mut rsp = w.responder();
        let out = w.run(&mut ini, &mut rsp, None);
        assert_eq!(out.types()[..2], [6, 8], "the binder does not verify: reject");
    });
}

#[test]
fn a_responder_takes_no_early_data_unless_told_to() {
    let cfg = pinc_security::ResponderConfig::new(
        world().rp.id,
        pinc_security::ConnId::new(b"respond0").unwrap(),
        pinc_security::AlpnList::new(&[ALPN]).unwrap(),
    );
    assert!(!cfg.early_data);
}

#[test]
fn end_wipes_initiator_queued_secrets() {
    big_stack(|| {
        let mut w = world();
        let first = w.full();
        w.mint_tickets(&first, 1);
        let dial = w.dial();
        let mut i = w.initiator_with(dial, ALPN, false, true);
        assert!(matches!(i.poll_output(), Some(Output::Send { .. })));
        i.end();
        assert!(
            i.poll_output().is_none(),
            "an ended initiator still hands out its 0-RTT keys"
        );
    });
}

#[test]
fn end_wipes_responder_queued_secrets() {
    big_stack(|| {
        let mut w = world();
        let first = w.full();
        w.mint_tickets(&first, 1);
        let dial = w.dial();
        let mut i = w.initiator_with(dial, ALPN, false, true);
        let hello = match i.poll_output() {
            Some(Output::Send { data, .. }) => data.to_vec(),
            _ => panic!("no hello"),
        };
        let mut r = w.responder();
        let mut env = Env {
            provider: &w.r_prov,
            now: w.now,
            drbg: &mut w.r_drbg,
        };
        r.handle(&mut env, &mut w.stores, &hello).unwrap();
        r.end();
        let mut after = Vec::new();
        while let Some(o) = r.poll_output() {
            after.push(match o {
                Output::Send { .. } => "send",
                Output::Event(Event::EarlyKeys(_)) => "early",
                Output::Event(Event::Established(_)) => "established",
                Output::Event(Event::ResumeRejected) => "resume_rejected",
                Output::Event(Event::Failed(_)) => "failed",
                Output::Key(_) => "key",
            });
        }
        assert!(after.is_empty(), "an ended responder still hands out {after:?}");
    });
}
