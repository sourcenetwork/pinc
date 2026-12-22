//! The record keys of a connection: early (0-RTT) keys, the 1-RTT keys of both directions and the key roll.
//!
//! # The key roll
//!
//! A roll replaces both directions' keys with ones that depend on a fresh ML-KEM and X25519 exchange, so a stolen
//! secret does not unlock the keys after it (see `pinc_security::keyroll`). It runs when a key reached its AEAD limit
//! (2^22 AES-128-GCM packets sealed, or the ChaCha20-Poly1305 failed-open count), when the sending key sealed
//! `Config::key_update_after` packets, or when the keys are 10 minutes old.
//!
//! 1. The side whose key is due sends a REKEY request and sends it again every probe timeout until it is answered.
//! 2. The peer answers with its own value, the identifier of the request it answers and a floor: the lowest packet
//!    number it will seal under the new keys. It stages the new keys but keeps sending under the old ones. A repeated
//!    request is answered again with the same answer, also while its keys are staged.
//! 3. On the answer the requester switches its sending key at once and flips the phase bit of its packets; it stages
//!    the new receive key.
//! 4. The first packet that authenticates under the new receive key promotes it. The side that answered then
//!    switches its sending key and flips its phase bit. The old receive key is kept for one probe timeout, for
//!    packets that arrive late.
//!
//! The answer is therefore always sealed under keys the requester has, however often it is repeated.
//!
//! # The REKEY frame
//!
//! A REKEY frame carries half of a request or of an answer (`pinc_security::keyroll` has the layout), and a packet
//! carries at most one: the two halves go out in consecutive packets. The receiver acts when it holds both. A request
//! is sent again, both halves, every probe timeout until it is answered; an answer that lost a half is sent again at
//! once. One half of a repeated request is enough to have the answer sent again. A request that arrives in a packet
//! opened under the previous generation's key is a late copy of a settled roll and is ignored. The bodies wait in one
//! chunk of the connection's pool ([`bodies`]), held while a roll is under way or half a message is there; with no chunk
//! to spare the roll starts, or the request is answered, at a later try.
//!
//! Invariants: a receive key of the next generation is installed only after a packet authenticated under it, so a
//! forged phase bit costs one failed open and changes nothing; a generation only moves forward; the sending key of
//! the old generation never seals again after the switch.

use pinc_crypto::{CryptoError, Provider};
use pinc_security::keyroll::{self, Rekey, Roll, RollMessage};
use pinc_security::{EarlyKeys, Env, Failure, HeaderKey, PacketKey, RecordError, Traffic};

mod bodies;
#[cfg(feature = "trace")]
pub(super) mod trace;

use self::bodies::Bodies;
use super::event::code;
use super::{Connection, Phase};
use crate::stream::StreamSource;
use crate::stream::pool::BufferPool;

/// A packet key and the header key that goes with it.
pub(crate) struct Dir<P: Provider> {
    pub(crate) pk: PacketKey<P>,
    pub(crate) hk: HeaderKey<P>,
}

impl<P: Provider> Dir<P> {
    pub(crate) fn early(p: &P, e: &EarlyKeys) -> Result<Self, CryptoError> {
        Ok(Self {
            pk: PacketKey::from_secret(p, e.aead, &e.secret)?,
            hk: HeaderKey::from_secret(p, e.aead, &e.secret)?,
        })
    }
}

/// The sending keys of the 1-RTT space.
pub(crate) struct SendKeys<P: Provider> {
    pub(crate) pk: PacketKey<P>,
    pub(crate) hk: HeaderKey<P>,
    pub(crate) phase: bool,
    /// When these keys were installed, for the 10-minute age.
    since: u64,
}

/// Which receive key a packet is to be opened with.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Sel {
    Current,
    Previous,
    Next,
}

/// The receive key of the next generation and the lowest packet number the peer may seal under it.
struct Staged<P: Provider> {
    pk: PacketKey<P>,
    floor: u64,
}

/// The receiving keys of the 1-RTT space.
pub(crate) struct RecvKeys<P: Provider> {
    pub(crate) hk: HeaderKey<P>,
    cur: PacketKey<P>,
    phase: bool,
    first_pn: u64,
    prev: Option<(PacketKey<P>, u64)>,
    next: Option<Staged<P>>,
}

impl<P: Provider> RecvKeys<P> {
    /// Drop the previous generation once its hold time passed.
    pub(crate) fn expire(&mut self, now: u64) {
        if self.prev.as_ref().is_some_and(|(_, until)| *until <= now) {
            self.prev = None;
        }
    }

    /// Choose the key for a packet with phase bit `phase` and full number `pn`.
    ///
    /// # Errors
    /// [`RecordError::Authentication`] when no key can apply: the phase differs, and either no next generation is
    /// staged (a roll the peer did not start, or a forged phase bit) or the previous generation is gone.
    pub(crate) fn select(&mut self, _p: &P, phase: bool, pn: u64) -> Result<Sel, RecordError> {
        if phase == self.phase {
            return Ok(Sel::Current);
        }
        match &self.next {
            Some(n) if pn >= n.floor => Ok(Sel::Next),
            _ if pn < self.first_pn && self.prev.is_some() => Ok(Sel::Previous),
            _ => Err(RecordError::Authentication),
        }
    }

    pub(crate) fn key_mut(&mut self, sel: Sel) -> Option<&mut PacketKey<P>> {
        match sel {
            Sel::Current => Some(&mut self.cur),
            Sel::Previous => self.prev.as_mut().map(|(k, _)| k),
            Sel::Next => self.next.as_mut().map(|n| &mut n.pk),
        }
    }

    /// A packet `pn` authenticated under the next generation: it becomes current and the old one is kept until
    /// `hold_until`.
    pub(crate) fn promote(&mut self, pn: u64, hold_until: u64) {
        if let Some(next) = self.next.take() {
            let old = core::mem::replace(&mut self.cur, next.pk);
            self.prev = Some((old, hold_until));
            self.phase = !self.phase;
            self.first_pn = pn;
        }
    }

    /// Note a packet received under the current key (keeps the first number of the phase as the lowest seen).
    pub(crate) fn note(&mut self, pn: u64) {
        self.first_pn = self.first_pn.min(pn);
    }
}

/// All the keys a connection holds, and its roll.
pub(crate) struct Keys<P: Provider> {
    pub(crate) early_send: Option<Dir<P>>,
    pub(crate) early_recv: Option<Dir<P>>,
    pub(crate) send: Option<SendKeys<P>>,
    pub(crate) recv: Option<RecvKeys<P>>,
    roll: Roll,
    /// The sending key of the next generation, kept back until the peer shows it holds the new keys.
    staged_send: Option<PacketKey<P>>,
    /// The public bodies of the roll under way.
    bodies: Bodies,
    /// A message waiting for a packet.
    out: Option<RollMessage>,
    /// The message whose first half went out and whose second half is to follow.
    tail: Option<RollMessage>,
    /// The last answer sent, kept so a lost one can be sent again.
    last_answer: Option<RollMessage>,
    /// When the pending request last went out.
    request_at: Option<u64>,
    /// The log of the key layer (trace validation only).
    #[cfg(feature = "trace")]
    rec: trace::Recorder,
}

impl<P: Provider> Keys<P> {
    pub(crate) const fn new(client: bool) -> Self {
        Self {
            early_send: None,
            early_recv: None,
            send: None,
            recv: None,
            roll: Roll::new(client),
            staged_send: None,
            bodies: Bodies::new(),
            out: None,
            tail: None,
            last_answer: None,
            request_at: None,
            #[cfg(feature = "trace")]
            rec: trace::Recorder::new(),
        }
    }

    /// Install the 1-RTT keys of an established session at `now`; the early keys are no longer needed for sending.
    pub(crate) fn install(&mut self, p: &P, traffic: &Traffic, now: u64) -> Result<(), CryptoError> {
        let s = traffic.send_keys(p)?;
        let r = traffic.recv_keys(p)?;
        self.send = Some(SendKeys {
            pk: s.packet,
            hk: s.header,
            phase: false,
            since: now,
        });
        self.recv = Some(RecvKeys {
            hk: r.header,
            cur: r.packet,
            phase: false,
            first_pn: 0,
            prev: None,
            next: None,
        });
        self.early_send = None;
        Ok(())
    }

    /// Whether a roll should start now: none is under way, and a key reached its AEAD limit, the sending key
    /// sealed `after` packets, or the keys are 10 minutes old.
    pub(crate) fn roll_due(&self, now: u64, after: u64) -> bool {
        match (&self.send, &self.recv) {
            (Some(s), Some(r)) => {
                self.roll.is_idle()
                    && self.staged_send.is_none()
                    && r.next.is_none()
                    && keyroll::due(&s.pk, &r.cur, now.saturating_sub(s.since), after)
            }
            _ => false,
        }
    }

    /// Whether the peer moved to a generation we have not followed with the sending key.
    pub(crate) fn behind_peer(&self) -> bool {
        self.staged_send.is_some()
    }

    /// Move the sending key to the staged generation and flip its phase bit.
    ///
    /// # Errors
    /// [`RecordError::Authentication`] if no generation is staged.
    pub(crate) fn update_send(&mut self, now: u64) -> Result<(), RecordError> {
        let (Some(s), Some(next)) = (self.send.as_mut(), self.staged_send.take()) else {
            return Err(RecordError::Authentication);
        };
        s.pk = next;
        s.phase = !s.phase;
        s.since = now;
        Ok(())
    }

    /// Start a roll: queue the request. Returns whether one started: a failing generator or a pool with no chunk to
    /// spare leaves the roll for the next attempt.
    fn begin(&mut self, env: &mut Env<'_, P>, pool: &mut BufferPool<'_>) -> bool {
        let started = self
            .bodies
            .open(pool)
            .and_then(|(body, _)| self.roll.start(env, body).ok());
        if let Some(request) = started {
            self.bodies.set_sent(request);
            self.out = Some(request);
            self.request_at = None;
        } else {
            self.settle_bodies(pool);
        }
        started.is_some()
    }

    /// The half of a message to send now, if any: the first half of the message waiting, the second half of the one
    /// begun, or the request again once a probe timeout `pto` passed without an answer.
    pub(crate) fn poll_rekey(&mut self, now: u64, pto: u64) -> Option<(RollMessage, bool)> {
        let resend = |k: &Self| {
            k.roll
                .pending()
                .filter(|_| k.request_at.is_none_or(|t| now >= t.saturating_add(pto)))
        };
        let (m, second) = if let Some(m) = self.out.take() {
            (m, false)
        } else if let Some(m) = self.tail.take().filter(|m| self.bodies.sends(m)) {
            (m, true)
        } else {
            (resend(self)?, false)
        };
        if m.answer {
            self.last_answer = Some(m);
        } else {
            self.request_at = Some(now);
        }
        self.tail = (!second).then_some(m);
        Some((m, second))
    }

    /// The bytes of a half that [`Self::poll_rekey`] gave.
    pub(crate) fn rekey_half<'p>(&self, pool: &'p BufferPool<'_>, m: &RollMessage, second: bool) -> Option<Rekey<'p>> {
        self.bodies.half(pool, m, second)
    }

    /// Give the chunk of the bodies back once no message can need it: none waits to be sent (again) or is half there.
    pub(crate) fn settle_bodies(&mut self, pool: &mut BufferPool<'_>) {
        let sending =
            self.out.is_some() || self.tail.is_some() || self.staged_send.is_some() || self.roll.pending().is_some();
        self.bodies.settle(pool, sending);
    }

    /// Give the chunk of the bodies back (the connection is going away).
    pub(crate) fn release_bodies(&mut self, pool: &mut BufferPool<'_>) {
        self.bodies.clear(pool);
    }

    /// A lost answer goes out again, both halves. Nothing happens once the peer showed it holds the new keys: it has
    /// the answer.
    pub(crate) fn requeue_answer(&mut self) {
        if !self.last_answer.is_some_and(|m| self.bodies.sends(&m)) {
            return;
        }
        if self.out.is_none() {
            self.out = self.last_answer;
        }
        #[cfg(feature = "trace")]
        if self.rec.on {
            self.rec.log.push((trace::KeyEvent::AnswerRequeued, None));
        }
    }

    /// A lost request goes out again, both halves, at the next opportunity.
    pub(crate) fn request_lost(&mut self) {
        self.request_at = None;
        self.tail = self.tail.filter(|m| m.answer);
        #[cfg(feature = "trace")]
        if self.rec.on {
            self.rec.log.push((trace::KeyEvent::RequestLost, None));
        }
    }

    /// When the pending request goes out again, if one is waiting for its answer.
    pub(crate) fn rekey_deadline(&self, pto: u64) -> Option<u64> {
        self.roll.pending()?;
        self.request_at.map(|t| t.saturating_add(pto))
    }

    /// Whether a half that arrived is of use: of the answer to the request that is out, or of a request this side would
    /// answer now. A repeat of the request answered last is of use whole or not, while the answer is held.
    fn wants(&self, m: &RollMessage) -> bool {
        if m.answer {
            return self.roll.pending().is_some_and(|r| r.id == m.id);
        }
        if let Some(answer) = self.roll.repeat(&m.id) {
            return self.bodies.sends(&answer);
        }
        !(self.recv.as_ref().is_none_or(|r| r.next.is_some()) || self.roll.ignores_requests())
    }

    /// The peer asked for a roll and its request is whole: stage the new keys and queue the answer; a repeat of the
    /// request answered last only queues its answer again. `next_pn` is the next packet number this side will seal, a
    /// floor for every packet it seals under the new keys.
    fn on_request(
        &mut self,
        env: &mut Env<'_, P>,
        pool: &mut BufferPool<'_>,
        request: &RollMessage,
        next_pn: u64,
    ) -> Result<(), Failure> {
        if let Some(answer) = self.roll.repeat(&request.id) {
            self.out = Some(answer);
            return Ok(());
        }
        let (Some(s), Some(r)) = (self.send.as_ref(), self.recv.as_mut()) else {
            return Err(Failure::UnexpectedMessage);
        };
        let (sent, came) = self.bodies.open(pool).ok_or(Failure::OutOfMemory)?;
        let body = sent.first_chunk_mut().ok_or(Failure::OutOfMemory)?;
        let answered = self.roll.on_request(env, request, came, next_pn, body)?;
        if let Some(fresh) = answered.fresh {
            let p = env.provider;
            self.bodies.set_sent(answered.answer);
            self.staged_send = Some(s.pk.rolled(p, &fresh).map_err(|_| Failure::KeyOperation)?);
            r.next = Some(Staged {
                pk: r.cur.rolled(p, &fresh).map_err(|_| Failure::KeyOperation)?,
                floor: 0,
            });
        }
        self.out = Some(answered.answer);
        Ok(())
    }

    /// The peer answered and its answer is whole: switch the sending key at once and stage the new receive key.
    fn on_answer(
        &mut self,
        env: &Env<'_, P>,
        pool: &mut BufferPool<'_>,
        answer: &RollMessage,
        now: u64,
    ) -> Result<(), Failure> {
        let (Some(s), Some(r)) = (self.send.as_mut(), self.recv.as_mut()) else {
            return Err(Failure::UnexpectedMessage);
        };
        let (sent, came) = self.bodies.open(pool).ok_or(Failure::OutOfMemory)?;
        let body = came.first_chunk().ok_or(Failure::OutOfMemory)?;
        let done = self.roll.on_answer(env, answer, sent, body)?;
        let p = env.provider;
        r.next = Some(Staged {
            pk: r.cur.rolled(p, &done.fresh).map_err(|_| Failure::KeyOperation)?,
            floor: done.peer_switch_pn,
        });
        s.pk = s.pk.rolled(p, &done.fresh).map_err(|_| Failure::KeyOperation)?;
        s.phase = !s.phase;
        s.since = now;
        self.request_at = None;
        self.tail = None;
        Ok(())
    }
}

conn_impl! {
    /// Start a roll if the keys are due. The send path calls this before it builds packets.
    pub(super) fn roll_tick(&mut self, env: &mut Env<'_, P>) {
        if self.phase != Phase::Connected || !self.keys.roll_due(env.now, self.cfg.key_update_after) {
            return;
        }
        let began = self.keys.begin(env, &mut self.pool);
        #[cfg(feature = "trace")]
        if began {
            self.trace_note(trace::KeyEvent::Begun { now: env.now });
        }
        #[cfg(not(feature = "trace"))]
        let _ = began;
    }

    /// The half of a REKEY message to send now, if any (see [`Keys::poll_rekey`]).
    pub(super) fn poll_rekey(&mut self, now: u64) -> Option<(RollMessage, bool)> {
        let pto = self.rec.pto_duration();
        self.keys.poll_rekey(now, pto)
    }

    /// When the pending REKEY request is due to be sent again, if one waits for its answer.
    pub fn rekey_deadline(&self) -> Option<u64> {
        self.keys.rekey_deadline(self.rec.pto_duration())
    }

    /// A received REKEY message. Once a request is whole it stages the new keys and queues the answer; once an answer
    /// is, it switches the sending key. A message that does not fit the state of the roll is dropped, and so is a
    /// request that arrived under the previous generation's key (`old_key`).
    pub(super) fn on_rekey(&mut self, env: &mut Env<'_, P>, rekey: &Rekey<'_>, old_key: bool) {
        let m = rekey.message();
        // A late copy of a request of the previous generation belongs to a roll that is settled.
        let wanted = (m.answer || !old_key) && self.keys.wants(&m);
        // One half of a repeated request is enough: its answer is there already.
        let whole = wanted
            && ((!m.answer && self.keys.roll.repeat(&m.id).is_some()) || self.keys.bodies.take(&mut self.pool, rekey));
        #[cfg(feature = "trace")]
        {
            self.keys.rec.rx = Some(trace::Note { message: m, second: rekey.is_second(), whole });
        }
        if !whole {
            return;
        }
        let result = if m.answer {
            self.keys.on_answer(env, &mut self.pool, &m, env.now)
        } else {
            let next_pn = self.next_pn;
            self.keys.on_request(env, &mut self.pool, &m, next_pn)
        };
        self.keys.settle_bodies(&mut self.pool);
        if let Err(f) = result
            && f.is_fatal()
        {
            self.violation(env.now, code::INTERNAL);
        }
    }
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use pinc_crypto::{Drbg, Software};

    use super::*;

    /// A request that is lost before its second half went out is sent again from its first half, at once.
    #[test]
    fn a_lost_request_starts_over_with_its_first_half() {
        let (mut keys, mut pool) = (Keys::<Software>::new(true), BufferPool::new_boxed(2));
        let mut drbg = Drbg::new(&[1u8; 32]);
        let mut env = Env {
            provider: &Software,
            now: 0,
            drbg: &mut drbg,
        };
        assert!(keys.begin(&mut env, &mut pool));
        let mut half = || keys.poll_rekey(5, 100).map(|(_, second)| second);
        assert_eq!([half(), half(), half()], [Some(false), Some(true), None]);
        keys.request_lost();
        assert_eq!(keys.poll_rekey(6, 100).map(|(_, second)| second), Some(false));
        keys.request_lost();
        let mut half = || keys.poll_rekey(6, 100).map(|(_, second)| second);
        assert_eq!([half(), half(), half()], [Some(false), Some(true), None]);
    }
}
