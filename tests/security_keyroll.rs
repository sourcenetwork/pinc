//! The key roll state machine and the schedule: the REKEY encoding, the exchange, the collision rule, the triggers
//! and the post-compromise property.
#![allow(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::too_many_lines,
    clippy::many_single_char_names,
    clippy::similar_names,
    unreachable_pub
)]

use pinc_crypto::{Aead, Drbg, Provider, Secret, Software, Transcript, extract};
use pinc_security::keyroll::{ANSWER_LEN, ID_LEN, MAX_KEY_AGE_NS, MAX_REKEY_LEN, REQUEST_LEN, due, request_id};
use pinc_security::{Env, Failure, Limits, PacketKey, Rekey, Roll, RollMessage, roll_secret};

fn env<'a>(p: &'a Software, drbg: &'a mut Drbg) -> Env<'a, Software> {
    Env {
        provider: p,
        now: 0,
        drbg,
    }
}

/// One side of a roll: its machine, its generator, and the public bodies it wrote.
struct Side {
    roll: Roll,
    drbg: Drbg,
    request: [u8; REQUEST_LEN],
    answer: [u8; ANSWER_LEN],
}

impl Side {
    fn new(dialer: bool) -> Self {
        Self::seeded(dialer, if dialer { 1 } else { 2 })
    }

    fn seeded(dialer: bool, seed: u8) -> Self {
        Self {
            roll: Roll::new(dialer),
            drbg: Drbg::new(&[seed; 32]),
            request: [0; REQUEST_LEN],
            answer: [0; ANSWER_LEN],
        }
    }

    fn ask(&mut self) -> Result<RollMessage, Failure> {
        self.roll.start(&mut env(&Software, &mut self.drbg), &mut self.request)
    }

    /// Answer `request` with public body `asked`: the answer, and the value to roll with if the request is new.
    fn reply(
        &mut self,
        request: &RollMessage,
        asked: &[u8; REQUEST_LEN],
        switch_pn: u64,
    ) -> Result<(RollMessage, Option<Secret<32>>), Failure> {
        let mut env = env(&Software, &mut self.drbg);
        let done = self
            .roll
            .on_request(&mut env, request, asked, switch_pn, &mut self.answer)?;
        Ok((done.answer, done.fresh))
    }

    /// Take `answer` with public body `body`: the value to roll with and the peer's switch number.
    fn finish(&mut self, answer: &RollMessage, body: &[u8; ANSWER_LEN]) -> Result<(Secret<32>, u64), Failure> {
        let env = env(&Software, &mut self.drbg);
        let done = self.roll.on_answer(&env, answer, &self.request, body)?;
        Ok((done.fresh, done.peer_switch_pn))
    }
}

/// One roll that `a` asks for; returns each side's value and the answer.
fn exchange(a: &mut Side, b: &mut Side, switch_pn: u64) -> (Secret<32>, Secret<32>, RollMessage) {
    let request = a.ask().unwrap();
    let (answer, theirs) = b.reply(&request, &a.request, switch_pn).unwrap();
    let (ours, peer_switch_pn) = a.finish(&answer, &b.answer).unwrap();
    assert_eq!(peer_switch_pn, switch_pn);
    (ours, theirs.unwrap(), answer)
}

#[test]
fn rekey_messages_encode_and_decode_exactly() {
    let request = RollMessage {
        answer: false,
        id: [3; ID_LEN],
        switch_pn: 0,
    };
    let answer = RollMessage {
        answer: true,
        id: [3; ID_LEN],
        switch_pn: 1 << 40,
    };
    let mut body = [7u8; REQUEST_LEN];
    body[REQUEST_LEN / 2..].fill(8);
    let mut buf = [0u8; MAX_REKEY_LEN];
    for (message, second, kind, len) in [
        (request, false, 2, 1 + 8 + 608),
        (request, true, 3, 1 + 8 + 608),
        (answer, false, 4, 1 + 8 + 6 + 560),
        (answer, true, 5, 1 + 8 + 6 + 560),
    ] {
        let rekey = message.half(second, &body).unwrap();
        let n = rekey.encode(&mut buf).unwrap();
        assert_eq!((buf[0], n), (kind, len), "2^40 takes six varint bytes");
        assert_eq!((n, &buf[1..9]), (rekey.encoded_len(), &[3u8; 8][..]));
        assert!(n <= MAX_REKEY_LEN);
        assert_eq!(Rekey::decode(&buf[..n]).unwrap(), rekey);
        // Strict: a trailing byte, a short message and a short buffer are refused.
        assert!(Rekey::decode(&buf[..n - 1]).is_err());
        let longer = [&buf[..n], &[0]].concat();
        assert!(Rekey::decode(&longer).is_err());
        assert!(rekey.encode(&mut [0u8; 200]).is_err());
        // The two kinds of the roll without ML-KEM (0 and 1), and kinds nobody knows.
        for kind in [0u8, 1, 6, 255] {
            let mut other = buf;
            other[0] = kind;
            assert!(Rekey::decode(&other[..n]).is_err(), "kind {kind}");
        }
    }
    assert!(Rekey::decode(&[]).is_err());
    // A switch number of 2^63 or more has no encoding, and a body that is too short has no halves.
    let big = RollMessage {
        switch_pn: u64::MAX,
        ..answer
    };
    assert!(big.half(false, &body).unwrap().encode(&mut buf).is_err());
    assert!(request.half(true, &body[1..]).is_none());
    // The two halves of a body are the body.
    let halves = [false, true].map(|second| request.half(second, &body).unwrap().half());
    assert_eq!(halves.concat(), body);
}

#[test]
fn both_sides_compute_the_same_value_and_roll_in_step() {
    let p = Software;
    for aead in [Aead::ChaCha20Poly1305, Aead::Aes128Gcm] {
        let (mut a, mut b) = (Side::new(true), Side::new(false));
        let (ours, theirs, answer) = exchange(&mut a, &mut b, 500);
        assert_eq!(ours.expose(), theirs.expose());
        assert!(answer.answer && answer.switch_pn == 500);
        assert!(a.roll.is_idle() && b.roll.is_idle());
        assert_eq!((a.roll.rolls(), b.roll.rolls()), (1, 1));
        // The key of a direction rolls with the shared value, and the peers agree.
        let secret = Secret::new([1; 32]);
        let key = |fresh| {
            PacketKey::from_secret(&p, aead, &secret)
                .unwrap()
                .rolled(&p, fresh)
                .unwrap()
        };
        let (mut tx, mut rx) = (key(&ours), key(&theirs));
        let mut buf = *b"after the roll";
        let tag = tx.seal(&p, 0, b"h", &mut buf).unwrap();
        rx.open(&p, 0, b"h", &mut buf, &tag).unwrap();
        assert_eq!(&buf, b"after the roll");
        assert_eq!((tx.generation(), rx.generation()), (1, 1));
    }
}

#[test]
fn a_request_goes_out_again_until_it_is_answered_and_a_duplicate_gets_the_same_answer() {
    let (mut a, mut b) = (Side::new(true), Side::new(false));
    assert!(a.roll.pending().is_none());
    let request = a.ask().unwrap();
    let asked = a.request;
    assert_eq!(a.roll.pending(), Some(request), "offered again while unanswered");
    assert_eq!(a.ask().unwrap_err(), Failure::UnexpectedMessage, "one roll at a time");
    assert_eq!(a.request, asked, "the refusal left the body");
    let (first, theirs) = b.reply(&request, &asked, 10).unwrap();
    let body = b.answer;
    // The answer was lost: the request arrives again and gets the same answer and no second key.
    let (again, none) = b.reply(&request, &asked, 99).unwrap();
    assert!(none.is_none());
    assert_eq!(
        (again, b.answer),
        (first, body),
        "the first switch number and body stand"
    );
    assert_eq!(b.roll.repeat(&request.id), Some(first));
    assert_eq!(b.roll.rolls(), 1);
    // The answer completes the roll once; a repeat is stale.
    let (ours, _) = a.finish(&first, &body).unwrap();
    assert_eq!(ours.expose(), theirs.unwrap().expose());
    assert_eq!(a.finish(&first, &body).unwrap_err(), Failure::UnexpectedMessage);
    assert!(a.roll.pending().is_none());
    // A request is not an answer and an answer is not a request.
    assert_eq!(a.finish(&request, &body).unwrap_err(), Failure::UnexpectedMessage);
    assert_eq!(b.reply(&first, &asked, 1).unwrap_err(), Failure::UnexpectedMessage);
}

#[test]
fn when_both_sides_ask_at_once_the_dialing_side_wins() {
    let (mut dialer, mut acceptor) = (Side::new(true), Side::new(false));
    let from_dialer = dialer.ask().unwrap();
    let from_acceptor = acceptor.ask().unwrap();
    // The dialer ignores the acceptor's request and keeps its own out.
    assert!(dialer.roll.ignores_requests() && !acceptor.roll.ignores_requests());
    assert_eq!(
        dialer.reply(&from_acceptor, &acceptor.request, 5).unwrap_err(),
        Failure::UnexpectedMessage
    );
    assert_eq!(dialer.roll.pending(), Some(from_dialer));
    // The acceptor drops its own and answers the dialer's.
    let (answer, theirs) = acceptor.reply(&from_dialer, &dialer.request, 5).unwrap();
    assert!(acceptor.roll.pending().is_none());
    let (ours, _) = dialer.finish(&answer, &acceptor.answer).unwrap();
    assert_eq!(ours.expose(), theirs.unwrap().expose());
}

#[test]
fn an_answer_to_another_request_is_ignored() {
    let (mut a, mut b) = (Side::new(true), Side::new(false));
    // The first roll completes; its answer is still on the network.
    let (_, _, old) = exchange(&mut a, &mut b, 10);
    let (old_request, old_body) = (a.request, b.answer);
    // A second roll is out when the old answer arrives again: it is ignored and the second request stays out.
    let second = a.ask().unwrap();
    assert_ne!(old.id, request_id(&a.request));
    assert_eq!(old.id, request_id(&old_request));
    assert_eq!(a.finish(&old, &old_body).unwrap_err(), Failure::UnexpectedMessage);
    assert_eq!(a.roll.pending(), Some(second));
    assert_eq!(a.roll.rolls(), 1, "the ignored answer completed nothing");
    // The answer to the second request completes it, and both sides hold the same value.
    let (answer, theirs) = b.reply(&second, &a.request, 20).unwrap();
    let (ours, _) = a.finish(&answer, &b.answer).unwrap();
    assert_eq!(ours.expose(), theirs.unwrap().expose());
    // An answer whose identifier names no request is ignored too.
    let third = a.ask().unwrap();
    let (mut forged, _) = b.reply(&third, &a.request, 30).unwrap();
    forged.id[0] ^= 1;
    assert_eq!(a.finish(&forged, &b.answer).unwrap_err(), Failure::UnexpectedMessage);
    assert_eq!(a.roll.pending(), Some(third));
}

/// The value of a roll, computed here from its parts: `extract(H(request, answer), ss_K || ss_X)`.
fn by_hand(request: &[u8], answer: &[u8], ss_k: &[u8; 32], ss_x: &[u8; 32]) -> [u8; 32] {
    let mut t = Transcript::with_label("PINC 2026 v1 key roll id");
    t.absorb("request", request);
    t.absorb("answer", answer);
    let both: Vec<u8> = [&ss_k[..], &ss_x[..]].concat();
    extract(&t.snapshot(), &both)
}

#[test]
fn the_value_needs_both_secrets_and_both_messages() {
    let p = Software;
    let (mut a, mut b) = (Side::new(true), Side::new(false));
    // The seeds of the request are the first draws of its generator, in this order.
    let mut same = Drbg::new(&[1; 32]);
    let mut e = env(&p, &mut same);
    let (x, d, z) = (e.random().unwrap(), e.random().unwrap(), e.random().unwrap());
    let (ours, _, _) = exchange(&mut a, &mut b, 1);
    let (share, ct) = b.answer.split_first_chunk::<32>().unwrap();
    let ss_x = p.x25519_dh(&p.x25519_secret(&x), share).unwrap();
    let ss_k = p
        .kem_decapsulate(&p.kem_keygen(&d, &z).0, &p.kem_ciphertext(ct).unwrap())
        .unwrap();
    let (ss_k, ss_x) = (*ss_k.expose(), *ss_x.expose());
    assert_eq!(ours.expose(), &by_hand(&a.request, &b.answer, &ss_k, &ss_x));
    // Whoever has only one of the two secrets, or other messages, has another value.
    let mut request = a.request;
    request[40] ^= 1;
    let mut answer = b.answer;
    answer[40] ^= 1;
    for wrong in [
        by_hand(&a.request, &b.answer, &[0; 32], &ss_x),
        by_hand(&a.request, &b.answer, &ss_k, &[0; 32]),
        by_hand(&request, &b.answer, &ss_k, &ss_x),
        by_hand(&a.request, &answer, &ss_k, &ss_x),
    ] {
        assert_ne!(ours.expose(), &wrong);
    }
}

#[test]
fn a_changed_answer_gives_another_value() {
    // One bit of the X25519 value, or one bit of the ciphertext: the asking side then holds a key the peer does not.
    for at in [0, 32, ANSWER_LEN - 1] {
        let (mut a, mut b) = (Side::new(true), Side::new(false));
        let request = a.ask().unwrap();
        let (answer, theirs) = b.reply(&request, &a.request, 1).unwrap();
        b.answer[at] ^= 1;
        let (ours, _) = a.finish(&answer, &b.answer).unwrap();
        assert_ne!(ours.expose(), theirs.unwrap().expose(), "byte {at}");
    }
}

#[test]
fn a_request_with_a_weak_share_an_invalid_kem_key_or_another_body_is_refused() {
    let mut a = Side::new(true);
    let request = a.ask().unwrap();
    let mut weak = a.request;
    weak[..32].fill(0);
    // The coefficients of an encapsulation key are below 3329; twelve bits of ones are not.
    let mut invalid = a.request;
    invalid[32..35].fill(0xff);
    for body in [weak, invalid] {
        let mut b = Side::new(false);
        let named = RollMessage {
            id: request_id(&body),
            ..request
        };
        assert_eq!(b.reply(&named, &body, 1).unwrap_err(), Failure::InvalidPeerKey);
        assert_eq!((b.answer, b.roll.rolls()), ([0; ANSWER_LEN], 0));
        // Under the identifier of the request it was made from, the body is not looked at, and nothing changes.
        let own = b.ask().unwrap();
        assert_eq!(b.reply(&request, &body, 1).unwrap_err(), Failure::UnexpectedMessage);
        assert_eq!(b.roll.pending(), Some(own));
    }
    // So is an answer with a weak share; the request stays out.
    let mut b = Side::new(false);
    let (answer, _) = b.reply(&request, &a.request, 1).unwrap();
    b.answer[..32].fill(0);
    assert_eq!(a.finish(&answer, &b.answer).unwrap_err(), Failure::InvalidPeerKey);
    assert_eq!(a.roll.pending(), Some(request));
}

#[test]
fn a_roll_does_not_follow_from_the_old_secret_alone() {
    // Two rolls from the same old secret with different fresh values give unrelated keys, so an attacker who
    // stole the old secret but did not take part in the exchange cannot derive the new one.
    let old = Secret::new([5; 32]);
    let (one, _, _) = exchange(&mut Side::new(true), &mut Side::new(false), 1);
    let (two, _, _) = exchange(&mut Side::seeded(true, 3), &mut Side::seeded(false, 4), 1);
    assert_ne!(one.expose(), two.expose());
    assert_ne!(roll_secret(&old, &one).expose(), roll_secret(&old, &two).expose());
    // The next secret also differs from the old one run through a hash-only step.
    let mut hash_only = [0u8; 32];
    pinc_crypto::expand(old.expose(), "PINC 2026 v1 key roll", &[], &mut hash_only);
    assert_ne!(&hash_only, roll_secret(&old, &one).expose());
}

#[test]
fn a_roll_is_due_at_the_aead_limit_at_the_configured_count_and_at_ten_minutes() {
    let p = Software;
    let secret = Secret::new([3; 32]);
    let limits = Limits {
        aes_gcm_packets: 4,
        chacha_failures: 3,
    };
    let key = |aead| PacketKey::from_secret(&p, aead, &secret).unwrap().with_limits(limits);
    let mut buf = [0u8; 8];
    // Fresh keys are not due before the age, and are due at it.
    let (tx, rx) = (key(Aead::Aes128Gcm), key(Aead::Aes128Gcm));
    assert!(!due(&tx, &rx, MAX_KEY_AGE_NS - 1, 1 << 21));
    assert!(due(&tx, &rx, MAX_KEY_AGE_NS, 1 << 21));
    assert_eq!(MAX_KEY_AGE_NS, 600_000_000_000);
    // The configured packet count.
    let mut tx = key(Aead::Aes128Gcm);
    for pn in 0..2 {
        tx.seal(&p, pn, b"", &mut buf).unwrap();
    }
    assert!(!due(&tx, &rx, 0, 3));
    assert!(due(&tx, &rx, 0, 2));
    // The AES-GCM limit itself.
    for pn in 2..4 {
        tx.seal(&p, pn, b"", &mut buf).unwrap();
    }
    assert!(tx.limit_reached());
    assert!(due(&tx, &rx, 0, u64::MAX));
    // The ChaCha20-Poly1305 failed-open count, on the receiving key.
    let (tx, mut rx) = (key(Aead::ChaCha20Poly1305), key(Aead::ChaCha20Poly1305));
    let forged = [0u8; 16];
    for n in 0..3 {
        assert!(!due(&tx, &rx, 0, u64::MAX), "{n} failures");
        let mut copy = buf;
        rx.open(&p, 0, b"", &mut copy, &forged).unwrap_err();
    }
    assert!(rx.limit_reached());
    assert!(due(&tx, &rx, 0, u64::MAX));
    // The protocol's own limits.
    assert_eq!(Limits::default().aes_gcm_packets, 1 << 22);
}

#[test]
fn rolling_allocates_nothing() {
    let p = Software;
    let (mut a, mut b) = (Side::new(true), Side::new(false));
    let key = PacketKey::from_secret(&p, Aead::Aes128Gcm, &Secret::new([4; 32])).unwrap();
    let mut buf = [0u8; MAX_REKEY_LEN];
    let stats = pinc_tests::measure(|| {
        let request = a.ask().unwrap();
        let n = request.half(false, &a.request).unwrap().encode(&mut buf).unwrap();
        let request = Rekey::decode(&buf[..n]).unwrap().message();
        let (answer, _) = b.reply(&request, &a.request, 7).unwrap();
        let (fresh, _) = a.finish(&answer, &b.answer).unwrap();
        drop(key.rolled(&p, &fresh).unwrap());
    });
    assert_eq!(stats.count(), 0, "{stats:?}");
}

pinc_tests::install_counting_allocator!();
