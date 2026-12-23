//! The key roll: how a running session replaces its traffic keys without a new handshake.
//!
//! A roll runs a fresh ML-KEM-768 exchange beside a fresh X25519 one and mixes both secrets into both directions'
//! secrets, so a party that stole the old secrets but is not on the path now cannot derive the new keys, unless it
//! breaks both: `next = roll_secret(secret, fresh)`, where
//! `roll_secret(secret, fresh) = expand(extract(secret, fresh), "key roll")`. There is no hash-only successor of a key.
//!
//! # The exchange
//!
//! Two messages, the *request* and the *answer*:
//!
//! 1. the side whose key is due sends a request: a fresh X25519 public value and a fresh ML-KEM encapsulation key;
//! 2. the peer answers with its own fresh X25519 value, the ML-KEM ciphertext, the identifier of the request it
//!    answers and the packet number at which it switches to the new keys (the first number it seals under them);
//! 3. both sides compute `fresh = extract(H(request, answer), ss_K || ss_X)`, where `ss_K` is the ML-KEM secret,
//!    `ss_X` the X25519 one and `H` the hash of the two public bodies, and roll both directions with it. The side that
//!    answered switches at its announced number; the side that requested switches at its next packet after the
//!    answer. The packet header's phase bit marks the first packet under the new keys; the old keys stay for one
//!    probe timeout for packets that arrive late.
//!
//! # Wire form
//!
//! The public body of a request is `share(32) || encapsulation key(1184)` and that of an answer
//! `share(32) || ciphertext(1088)`: too long for the smallest datagram beside the rest of a packet. Each travels in two
//! halves of the same length, one per REKEY message ([`Rekey`]):
//!
//! `kind(1) || id(8) || [switch_pn(varint), in an answer] || half(608 in a request, 560 in an answer)`
//!
//! The kind is 2 and 3 for the halves of a request, 4 and 5 for those of an answer. The identifier is the first eight
//! bytes of the hash of the request's body ([`request_id`]); it says which halves belong together and which request an
//! answer is for. Kinds 0 and 1 belong to the X25519-only roll of earlier releases and are refused, as those releases
//! refuse kinds 2 to 5. The frame type that carries a message belongs to the transport's frame codec, and so does
//! putting the halves together.
//!
//! # State machine
//!
//! [`Roll`] holds one roll at a time. If both sides ask at once, the dialing side's request wins and the other side
//! drops its own and answers. A duplicate request (the answer was lost) gets the same answer again and no new
//! key. A request is sent again until it is answered ([`Roll::pending`]). Invariants: no I/O, clock or randomness
//! of its own; the public bodies are the caller's to keep; the exchange's secrets never leave [`Roll`]; each request
//! is used for one roll.

use pinc_crypto::provider::{KEM_CIPHERTEXT_LEN, KEM_ENCAPS_KEY_LEN};
use pinc_crypto::{Provider, Secret, Transcript};
use pinc_wire::{Reader, WireError, Writer};

use crate::error::Failure;
use crate::labels;
use crate::record::PacketKey;
use crate::schedule::mix_shared;
use crate::session::Env;

/// A key older than this many nanoseconds (10 minutes) is rolled, whatever it sealed.
pub const MAX_KEY_AGE_NS: u64 = 600 * 1_000_000_000;
/// The length of a request's identifier.
pub const ID_LEN: usize = 8;
/// The length of a request's public body: the X25519 value and the encapsulation key.
pub const REQUEST_LEN: usize = 32 + KEM_ENCAPS_KEY_LEN;
/// The length of an answer's public body: the X25519 value and the ciphertext.
pub const ANSWER_LEN: usize = 32 + KEM_CIPHERTEXT_LEN;
/// The longest REKEY message: half a request (half an answer is shorter, its switch number included).
pub const MAX_REKEY_LEN: usize = 1 + ID_LEN + REQUEST_LEN / 2;

const _: () = assert!(
    REQUEST_LEN.is_multiple_of(2)
        && ANSWER_LEN.is_multiple_of(2)
        && 1 + ID_LEN + pinc_wire::varint::MAX_LEN + ANSWER_LEN / 2 <= MAX_REKEY_LEN,
    "a body splits into equal halves, and half a request is the longest message"
);

/// The length of half a public body.
const fn half_len(answer: bool) -> usize {
    if answer { ANSWER_LEN / 2 } else { REQUEST_LEN / 2 }
}

/// The identifier of a request: the first [`ID_LEN`] bytes of the hash of its body.
pub fn request_id(request: &[u8; REQUEST_LEN]) -> [u8; ID_LEN] {
    let mut t = Transcript::with_label(labels::KEY_ROLL_ID);
    t.absorb("request", request);
    let mut id = [0u8; ID_LEN];
    id.iter_mut().zip(t.snapshot()).for_each(|(o, h)| *o = h);
    id
}

/// `extract(H(request, answer), ss_K || ss_X)`: what both sides roll with. The hash of the two bodies is public; it
/// ties the value to this exchange and no other.
fn fresh(request: &[u8; REQUEST_LEN], answer: &[u8; ANSWER_LEN], ss_k: &Secret<32>, ss_x: &Secret<32>) -> Secret<32> {
    let mut t = Transcript::with_label(labels::KEY_ROLL_ID);
    t.absorb("request", request);
    t.absorb("answer", answer);
    mix_shared(&Secret::new(t.snapshot()), ss_k, ss_x)
}

/// The two parts of a public body: the X25519 value and the ML-KEM key or ciphertext.
fn split(body: &[u8]) -> Result<(&[u8; 32], &[u8]), Failure> {
    body.split_first_chunk::<32>().ok_or(Failure::InvalidPeerKey)
}

/// Write a public body from its two parts.
fn join(body: &mut [u8], share: &[u8; 32], kem: &[u8]) {
    body.iter_mut().zip(share.iter().chain(kem)).for_each(|(o, b)| *o = *b);
}

/// A request or an answer, without its public body.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RollMessage {
    /// Whether this answers a request.
    pub answer: bool,
    /// The identifier of the request ([`request_id`]): of this one, or of the one it answers.
    pub id: [u8; ID_LEN],
    /// For an answer: the first packet number the sender seals under the new keys. Zero in a request.
    pub switch_pn: u64,
}

impl RollMessage {
    /// The first or the `second` half of this message, whose public body is at the front of `body`; `None` if `body`
    /// is too short.
    pub fn half<'a>(&self, second: bool, body: &'a [u8]) -> Option<Rekey<'a>> {
        let len = half_len(self.answer);
        let at = if second { len } else { 0 };
        Some(Rekey {
            message: *self,
            second,
            half: body.get(at..at + len)?,
        })
    }
}

/// One REKEY message: half of a request or of an answer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Rekey<'a> {
    message: RollMessage,
    second: bool,
    /// Always half a body of the message's kind: only [`RollMessage::half`] and [`Rekey::read`] make one.
    half: &'a [u8],
}

impl<'a> Rekey<'a> {
    /// The request or the answer it is half of.
    pub const fn message(&self) -> RollMessage {
        self.message
    }

    /// Whether this is the second half.
    pub const fn is_second(&self) -> bool {
        self.second
    }

    /// The half of the public body: 608 bytes of a request, 560 of an answer.
    pub const fn half(&self) -> &'a [u8] {
        self.half
    }

    /// The length of the encoded message.
    pub const fn encoded_len(&self) -> usize {
        let switch = if self.message.answer {
            pinc_wire::varint::encoded_len(self.message.switch_pn)
        } else {
            0
        };
        1 + ID_LEN + switch + self.half.len()
    }

    /// Append the message.
    ///
    /// # Errors
    /// [`WireError::BufferTooSmall`] if it does not fit; [`WireError::VarintOverflow`] for a switch number of 2^63
    /// or more.
    pub fn write(&self, w: &mut Writer<'_>) -> Result<(), WireError> {
        let m = &self.message;
        w.put_u8(match (m.answer, self.second) {
            (false, false) => 2,
            (false, true) => 3,
            (true, false) => 4,
            (true, true) => 5,
        })?;
        w.put_slice(&m.id)?;
        if m.answer {
            w.put_varint(m.switch_pn)?;
        }
        w.put_slice(self.half)
    }

    /// Read a message from the front of `r`, leaving what follows.
    ///
    /// # Errors
    /// A [`WireError`] for an unknown kind or a short message.
    pub fn read(r: &mut Reader<'a>) -> Result<Self, WireError> {
        let (answer, second) = match r.read_u8()? {
            2 => (false, false),
            3 => (false, true),
            4 => (true, false),
            5 => (true, true),
            _ => return Err(WireError::Unexpected("rekey kind")),
        };
        let id = r.read_array::<ID_LEN>()?;
        let switch_pn = if answer { r.read_varint()? } else { 0 };
        Ok(Self {
            message: RollMessage { answer, id, switch_pn },
            second,
            half: r.read_bytes(half_len(answer))?,
        })
    }

    /// The message as bytes in `buf`, and their count.
    ///
    /// # Errors
    /// As [`Rekey::write`].
    pub fn encode(&self, buf: &mut [u8]) -> Result<usize, WireError> {
        let mut w = Writer::new(buf);
        self.write(&mut w)?;
        Ok(w.written().len())
    }

    /// Parse a message that fills `buf` exactly.
    ///
    /// # Errors
    /// A [`WireError`] for an unknown kind, a short buffer or a trailing byte.
    pub fn decode(buf: &'a [u8]) -> Result<Self, WireError> {
        let mut r = Reader::new(buf);
        let rekey = Self::read(&mut r)?;
        if r.is_empty() {
            Ok(rekey)
        } else {
            Err(WireError::Unexpected("trailing bytes"))
        }
    }
}

/// What answering a request produced.
#[derive(Debug)]
pub struct Answered {
    /// The answer to send.
    pub answer: RollMessage,
    /// The value to roll with; `None` for a duplicate request (the keys already rolled, and the answer's body is the
    /// one written then).
    pub fresh: Option<Secret<32>>,
}

/// What a received answer produced.
#[derive(Debug)]
pub struct Completed {
    /// The value to roll with.
    pub fresh: Secret<32>,
    /// The first packet number the peer seals under the new keys.
    pub peer_switch_pn: u64,
}

/// The secrets of a request: the seed of its X25519 value and the two seeds of its ML-KEM key.
struct Seeds {
    x25519: Secret<32>,
    kem: [Secret<32>; 2],
}

enum State {
    Idle,
    /// A request is out, waiting for the answer.
    Requested {
        seeds: Seeds,
        request: RollMessage,
    },
}

/// The roll state machine of one connection.
pub struct Roll {
    dialer: bool,
    state: State,
    /// The answer to the last request answered, to repeat it for a duplicate request.
    last: Option<RollMessage>,
    rolls: u64,
}

impl core::fmt::Debug for Roll {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Roll")
            .field("dialer", &self.dialer)
            .field("rolls", &self.rolls)
            .finish_non_exhaustive()
    }
}

impl Roll {
    /// A machine for the dialing (`dialer`) or the accepting side.
    pub const fn new(dialer: bool) -> Self {
        Self {
            dialer,
            state: State::Idle,
            last: None,
            rolls: 0,
        }
    }

    /// Whether no request is out.
    pub const fn is_idle(&self) -> bool {
        matches!(self.state, State::Idle)
    }

    /// The answer to the last request answered.
    #[cfg(feature = "trace")]
    pub const fn last_answered(&self) -> Option<RollMessage> {
        self.last
    }

    /// How many rolls completed.
    pub const fn rolls(&self) -> u64 {
        self.rolls
    }

    /// The answer to send again if the request `id` repeats the last request answered; no key changes.
    pub fn repeat(&self, id: &[u8; ID_LEN]) -> Option<RollMessage> {
        self.last.filter(|a| a.id == *id)
    }

    /// Whether a request that repeats none is to be ignored: the dialing side's own request is out, and wins.
    pub const fn ignores_requests(&self) -> bool {
        self.dialer && !self.is_idle()
    }

    /// The request to send (again) while one is waiting for its answer.
    pub const fn pending(&self) -> Option<RollMessage> {
        match &self.state {
            State::Requested { request, .. } => Some(*request),
            State::Idle => None,
        }
    }

    /// Begin a roll: draw both fresh keys and write the request's public body into `body`.
    ///
    /// # Errors
    /// [`Failure::UnexpectedMessage`] if a roll is already under way; [`Failure::Randomness`] if the generator
    /// refuses. `body` is then unchanged.
    pub fn start<P: Provider>(
        &mut self,
        env: &mut Env<'_, P>,
        body: &mut [u8; REQUEST_LEN],
    ) -> Result<RollMessage, Failure> {
        if !self.is_idle() {
            return Err(Failure::UnexpectedMessage);
        }
        let seeds = Seeds {
            x25519: Secret::new(env.random()?),
            kem: [Secret::new(env.random()?), Secret::new(env.random()?)],
        };
        let p = env.provider;
        let [d, z] = &seeds.kem;
        let (_, ek) = p.kem_keygen(d.expose(), z.expose());
        let share = p.x25519_public(&p.x25519_secret(seeds.x25519.expose()));
        join(body, &share, &p.kem_encaps_key_bytes(&ek));
        let request = RollMessage {
            answer: false,
            id: request_id(body),
            switch_pn: 0,
        };
        self.state = State::Requested { seeds, request };
        Ok(request)
    }

    /// Answer `request`, whose public body is `asked`, and write the answer's body into `body`. `switch_pn` is the
    /// first packet number this side will seal under the new keys. A duplicate request leaves `body` as it is.
    ///
    /// If this side has its own request out, the dialer's wins: the dialing side ignores the peer's request, the
    /// accepting side drops its own and answers.
    ///
    /// # Errors
    /// [`Failure::UnexpectedMessage`] for an answer, for a request the dialing side ignores, and for one whose body is
    /// not the one its identifier names, unless it names the request answered last (nothing changes);
    /// [`Failure::InvalidPeerKey`] for a share that gives no shared secret or an invalid encapsulation key;
    /// [`Failure::Randomness`] if the generator refuses. `body` is then unchanged.
    pub fn on_request<P: Provider>(
        &mut self,
        env: &mut Env<'_, P>,
        request: &RollMessage,
        asked: &[u8; REQUEST_LEN],
        switch_pn: u64,
        body: &mut [u8; ANSWER_LEN],
    ) -> Result<Answered, Failure> {
        if request.answer {
            return Err(Failure::UnexpectedMessage);
        }
        if let Some(answer) = self.repeat(&request.id) {
            return Ok(Answered { answer, fresh: None });
        }
        if self.ignores_requests() || request_id(asked) != request.id {
            return Err(Failure::UnexpectedMessage);
        }
        self.state = State::Idle;
        let (seed, m) = (Secret::new(env.random()?), Secret::new(env.random()?));
        let p = env.provider;
        let (share, ek) = split(asked)?;
        let secret = p.x25519_secret(seed.expose());
        let ss_x = p.x25519_dh(&secret, share).map_err(|_| Failure::InvalidPeerKey)?;
        let ek = p.kem_encaps_key(ek).map_err(|_| Failure::InvalidPeerKey)?;
        let (ct, ss_k) = p.kem_encapsulate(&ek, m.expose())?;
        join(body, &p.x25519_public(&secret), &p.kem_ciphertext_bytes(&ct));
        let answer = RollMessage {
            answer: true,
            id: request.id,
            switch_pn,
        };
        self.last = Some(answer);
        self.rolls = self.rolls.saturating_add(1);
        Ok(Answered {
            answer,
            fresh: Some(fresh(asked, body, &ss_k, &ss_x)),
        })
    }

    /// Take the answer `answer` with public body `body` to the request that is out, whose own body is `request`.
    ///
    /// Nothing here shows that the peer computed the same value. A ciphertext that is not to this request's key gives
    /// another secret and no error, as ML-KEM specifies, and so does a share other than the peer's. The answer came in
    /// a packet the peer sealed, so only a peer at fault sends one; the two sides then hold different keys and the
    /// connection ends at its idle timeout.
    ///
    /// # Errors
    /// [`Failure::UnexpectedMessage`] for a request, when no request is out, or when the answer names another
    /// request (a stale or repeated answer; nothing changes);
    /// [`Failure::InvalidPeerKey`] for a share that gives no shared secret.
    pub fn on_answer<P: Provider>(
        &mut self,
        env: &Env<'_, P>,
        answer: &RollMessage,
        request: &[u8; REQUEST_LEN],
        body: &[u8; ANSWER_LEN],
    ) -> Result<Completed, Failure> {
        let State::Requested { seeds, request: out } = &self.state else {
            return Err(Failure::UnexpectedMessage);
        };
        if !answer.answer || answer.id != out.id {
            return Err(Failure::UnexpectedMessage);
        }
        let p = env.provider;
        let (share, ct) = split(body)?;
        let ss_x = p
            .x25519_dh(&p.x25519_secret(seeds.x25519.expose()), share)
            .map_err(|_| Failure::InvalidPeerKey)?;
        let [d, z] = &seeds.kem;
        let (dk, _) = p.kem_keygen(d.expose(), z.expose());
        let ss_k = p.kem_decapsulate(&dk, &p.kem_ciphertext(ct)?)?;
        let fresh = fresh(request, body, &ss_k, &ss_x);
        self.state = State::Idle;
        self.last = None;
        self.rolls = self.rolls.saturating_add(1);
        Ok(Completed {
            fresh,
            peer_switch_pn: answer.switch_pn,
        })
    }
}

/// When to roll: the keys of one connection direction pair, their age and the proactive packet count.
///
/// True when either key reached its AEAD limit ([`PacketKey::limit_reached`]: 2^22 AES-GCM packets sealed, or the
/// ChaCha20-Poly1305 failed-open count), when the sending key sealed `after` packets (a count at or below the AEAD
/// limit that keeps the roll ahead of it), or when the keys are [`MAX_KEY_AGE_NS`] old.
pub fn due<P: Provider>(send: &PacketKey<P>, recv: &PacketKey<P>, age_ns: u64, after: u64) -> bool {
    send.limit_reached() || recv.limit_reached() || send.sealed() >= after || age_ns >= MAX_KEY_AGE_NS
}
