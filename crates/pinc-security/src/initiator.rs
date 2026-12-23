//! The initiator state machine: dials a node and completes a full, prekey-short or resumption handshake.
//!
//! Invariants: no I/O, no clock, no randomness of its own. `new` queues the first message; the host feeds received
//! bytes to `handle`, answers key requests with `on_key_response` (or `answer_soft`), tells it about lost flights
//! with `retransmit`, and drains `poll_output`. The machine authenticates the responder before it sends anything
//! identifying: the Finish (which carries the initiator's identity) goes out only after the responder's signature
//! verified and its node id equals the dialed one. A fatal failure stops the machine and is reported once as an
//! event; a malformed or misplaced message is dropped with an error and changes nothing.
//!
//! Nothing in a Reply has authenticated until the responder's signature over the transcript verified under the dialed
//! node's key, nor in a resume Reply until its confirmation tag matched: a forger who saw the first flight can make a
//! Reply's sealed block open, since the prekey's encapsulation key and the ephemeral key are public in the full
//! Initial. So a Reply or a resume Reply that fails any check before that (its key share, its AEAD, the sealed
//! block, the identity in it, the signature) is dropped as [`Failure::Authentication`] and the machine waits for the
//! real one; the handshake still ends at the host's connect limit. Only a failure after the responder authenticated,
//! or of the host's own key operation, is fatal.
//!
//! The full flow is: Initial (or the short Initial when the responder is known to cache the prekey), then Reply,
//! a prekey decapsulation request, a signature request, and the Finish together with the established session.
//! With a ticket the flow is: resume Hello (and the 0-RTT keys, when [`InitiatorParams::early_data`] is on), then the
//! resume Reply and the established session; if the responder rejects the ticket the machine starts a full handshake by
//! itself, and so it does when the Hello stays unanswered: the third send is a full Initial under the same destination
//! id, never the short one, which is too short for a responder that did take the Hello to send its Reply again for. The
//! machine then still accepts a late resume Reply, which completes the resumed session and abandons the full handshake.
//!
//! A Hello carries an X25519 and an ML-KEM-768 public value, both made for it alone. The machine keeps only their seeds
//! and makes the ML-KEM keys again to open the Reply; the prekey has no part in a resumption, so its loss reveals
//! nothing of one.
//!
//! A prekey reject (the responder does not hold the prekey the short Initial named) is answered with the full Initial
//! once, at once, unless one was sent for a reject less than [`Initiator::set_reject_gap`] ago; the resends go on as
//! before, short while the host allows it. The host learns of a reject from [`Initiator::take_prekey_rejected`], to
//! forget that the peer holds its prekey.
//!
//! The sends are counted from the first. A resend of the Initial is the short one while the host allows short Initials
//! ([`Initiator::set_short_until`]: it heard a validated UDP path lately), whichever form the first send had, and the
//! full one otherwise; sends 3, 6, 9 and so on always carry the full prekey, so a lost or unroutable reject never
//! leaves the machine sending short Initials only.

use core::mem;

use pinc_crypto::identity::{MAX_SIGNATURE_LEN, verify};
use pinc_crypto::{Aead, NodeId, Provider, Secret, Transcript, ct_eq};
use pinc_wire::WireError;
use zeroize::Zeroize;

use crate::credit::CreditRecord;
use crate::error::Failure;
use crate::ids::{AeadSet, Alpn, ConnId, LocalIdentity, VERSION};
use crate::keys::{KeyRequest, KeyResponse, PrekeyInfo, SoftKeys};
use crate::labels;
use crate::message::{
    Finish, IdSig, Initial, InitialForm, MAX_MESSAGE_LEN, MessageType, PrekeyField, Reject, Reply, ResumeHello,
    ResumeReply, min_initial_len,
};
use crate::outbox::{Outbox, Pending};
use crate::schedule::{
    AppSecrets, HelloFields, InitialFields, absorb_credit, absorb_identity, absorb_reply, absorb_resume_reply,
    application_secrets, binder, confirmation, early_secret, echo, handshake_keys, hello_transcript,
    initial_transcript, mix_shared, open_handshake, psk_chain, seal_id_sig, signature_message,
};
use crate::session::{EarlyKeys, Env, Established, Output, Traffic};
use crate::tickets::{Ticket, TicketBatch, resume_until};

/// The send on which an unanswered resume Hello gives way to a full handshake.
pub const RESUME_TRIES: u32 = 3;
/// Every this many sends the short Initial carries the full prekey.
pub const FULL_EVERY: u32 = 3;
/// The shortest time between two full Initials sent for prekey rejects (500 ms), until the host sets another.
pub const REJECT_GAP: u64 = 500_000_000;

/// What an [`Initiator`] needs to start.
#[derive(Debug)]
pub struct InitiatorParams<'a> {
    /// The node being dialed. The responder must prove it is this node.
    pub peer: NodeId,
    /// The application protocol to speak.
    pub alpn: &'a [u8],
    /// This side's connection id.
    pub scid: ConnId,
    /// This node's identity.
    pub identity: &'a LocalIdentity,
    /// The prekey to use for this handshake (from [`crate::SoftPrekeys::acquire`] or the host's key store).
    pub prekey: &'a PrekeyInfo,
    /// Whether the responder is known to cache the prekey and the host judges a short Initial usable now, so it can
    /// be tried first, also for the full handshake that follows a rejected Hello. It also leaves short
    /// resends allowed until the host says otherwise ([`Initiator::set_short_until`]).
    pub peer_has_prekey: bool,
    /// A ticket for this peer and ALPN to resume with, if one is held.
    pub ticket: Option<Ticket>,
    /// How long after a full handshake its session and the sessions resumed from it may be resumed, in seconds: no
    /// ticket this side keeps or issues outlives that.
    pub ticket_lifetime_s: u32,
    /// Whether a resumption hands out the keys of a 0-RTT flight. Off, the machine never derives them and the host has
    /// nothing to protect data with until the session is established. Data sent under them has the ticket's
    /// secrecy only, and whoever records the flight can deliver it later.
    pub early_data: bool,
    /// This side's credit record; the peer receives it authenticated.
    pub credit: CreditRecord,
}

enum State {
    /// Waiting for the Reply (or a prekey reject).
    Reply {
        echo: [u8; 16],
    },
    /// Waiting for the resume Reply (or a resume reject).
    Resume {
        hello: SentHello,
        echo: [u8; 16],
    },
    /// Waiting for the host to decapsulate.
    Decap {
        aead: Aead,
        th1: [u8; 32],
        ss_x: Secret<32>,
        /// The echo of the state the machine goes back to when the Reply fails to open: a forged or damaged Reply is
        /// dropped (the transcript before it is in `back_th`).
        back: [u8; 16],
    },
    /// Waiting for the host to sign.
    Sign {
        aead: Aead,
        hs: Secret<32>,
        ck1: Secret<32>,
        th3: [u8; 32],
    },
    Done,
    Failed,
}

/// What the machine keeps of a resume Hello it sent, to take in the Reply.
struct SentHello {
    ck_psk: Secret<32>,
    aead: Aead,
    binder: [u8; 32],
    /// The seed of the X25519 key.
    x25519: Secret<32>,
    /// The FIPS 203 seeds `d` and `z` of the ML-KEM-768 key.
    kem: [Secret<32>; 2],
    remembered: CreditRecord,
    /// When the ticket expires, and with it the right to resume from the session it opens.
    resume_until: u64,
}

/// A resumption the machine stopped waiting for but still accepts a reply to.
struct Late {
    hello: SentHello,
    th: Transcript,
}

/// The initiator side of the handshake.
pub struct Initiator {
    peer: NodeId,
    alpn: Alpn,
    scid: ConnId,
    identity: LocalIdentity,
    prekey: PrekeyInfo,
    offer: AeadSet,
    credit: CreditRecord,
    peer_credit: CreditRecord,
    ticket_lifetime_s: u32,
    early_data: bool,
    dcid: ConnId,
    seed: Secret<32>,
    e: [u8; 32],
    th: Transcript,
    /// The transcript as it was before the Reply that is waiting to be opened.
    back_th: Transcript,
    sends: u32,
    /// The host knew the responder to cache the prekey when it dialed.
    cached: bool,
    /// A resend may be the short Initial while the clock is below this.
    short_until: u64,
    /// When the full Initial last went out for a prekey reject, the shortest time before another may, and whether
    /// the host was told of the reject yet.
    rejected_at: Option<u64>,
    reject_gap: u64,
    reject_news: bool,
    late: Option<Late>,
    out: Outbox,
    inbuf: [u8; MAX_MESSAGE_LEN],
    inlen: usize,
    state: State,
}

impl core::fmt::Debug for Initiator {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Initiator")
            .field("peer", &self.peer)
            .finish_non_exhaustive()
    }
}

impl Initiator {
    /// Start a handshake: queue the first message (a resume Hello if `params.ticket` is usable, else an Initial).
    ///
    /// # Errors
    /// [`Failure::InvalidParameter`] for an invalid ALPN; [`Failure::Randomness`] if the generator refuses.
    pub fn new<P: Provider>(env: &mut Env<'_, P>, params: InitiatorParams<'_>) -> Result<Self, Failure> {
        let alpn = Alpn::new(params.alpn).ok_or(Failure::InvalidParameter)?;
        let mut this = Self {
            peer: params.peer,
            alpn,
            scid: params.scid,
            identity: *params.identity,
            prekey: params.prekey.clone(),
            offer: AeadSet::offer(env.provider.capabilities()),
            credit: params.credit,
            peer_credit: CreditRecord::NONE,
            ticket_lifetime_s: params.ticket_lifetime_s,
            early_data: params.early_data,
            dcid: ConnId::default(),
            seed: Secret::new([0; 32]),
            e: [0; 32],
            th: Transcript::new(),
            back_th: Transcript::new(),
            sends: 0,
            cached: params.peer_has_prekey,
            // The host that knew the peer caches the prekey judged a short Initial fine when it dialed.
            short_until: if params.peer_has_prekey { u64::MAX } else { 0 },
            rejected_at: None,
            reject_gap: REJECT_GAP,
            reject_news: false,
            late: None,
            out: Outbox::new(),
            inbuf: [0; MAX_MESSAGE_LEN],
            inlen: 0,
            state: State::Failed,
        };
        // A side with no ticket lifetime does not resume at all, with a ticket kept from an earlier setting included.
        let usable = params.ticket.filter(|t| {
            params.ticket_lifetime_s > 0 && t.expiry >= env.now && t.peer == this.peer && t.alpn == this.alpn
        });
        if let Some(t) = usable {
            this.begin_resume(env, &t)?;
        } else {
            let short = this.short_first(env.now);
            this.begin_full(env, short, false)?;
        }
        Ok(this)
    }

    /// The key operation the machine waits for, if any: the same request `poll_output` announced once, readable
    /// again until `on_key_response` answers it.
    pub fn pending_key_request(&self) -> Option<KeyRequest<'_>> {
        self.out.request()
    }

    /// The next thing to do: a message to send, a key operation to perform, or an event.
    pub fn poll_output(&mut self) -> Option<Output<'_>> {
        self.out.poll()
    }

    /// Feed a received handshake message.
    ///
    /// # Errors
    /// A non-fatal [`Failure`] (the input was dropped, the state is unchanged) or a fatal one (the machine stopped
    /// and queued [`crate::Event::Failed`]).
    pub fn handle<P: Provider>(&mut self, env: &mut Env<'_, P>, input: &[u8]) -> Result<(), Failure> {
        if matches!(self.state, State::Failed) {
            return Err(Failure::Closed);
        }
        let result = self.dispatch(env, input);
        self.settle(result)
    }

    /// Deliver the host's answer to the key request last returned by `poll_output`.
    ///
    /// # Errors
    /// [`Failure::UnexpectedKeyResponse`] (nothing changes) if no request of that kind is outstanding; otherwise as
    /// [`Initiator::handle`].
    pub fn on_key_response<P: Provider>(&mut self, env: &mut Env<'_, P>, resp: KeyResponse<'_>) -> Result<(), Failure> {
        if matches!(self.state, State::Failed) {
            return Err(Failure::Closed);
        }
        let result = self.dispatch_key(env, resp);
        self.settle(result)
    }

    /// Answer the outstanding key request at once from software keys. Returns whether there was one.
    ///
    /// # Errors
    /// As [`Initiator::on_key_response`].
    pub fn answer_soft<P: Provider>(&mut self, env: &mut Env<'_, P>, keys: &SoftKeys<'_, P>) -> Result<bool, Failure> {
        let mut sig = [0u8; MAX_SIGNATURE_LEN];
        let Some(resp) = self.out.answer_soft(env, keys, &mut sig) else {
            return Ok(false);
        };
        let result = self.on_key_response(env, resp);
        sig.zeroize();
        result.map(|()| true)
    }

    /// Allow short Initials in resends while `env.now` is below `until`: the host heard a validated UDP path lately,
    /// so a lost reject costs one round trip, not a carrier's. Resends are full Initials once the time has passed.
    pub const fn set_short_until(&mut self, until: u64) {
        self.short_until = until;
    }

    /// Send the full Initial for a prekey reject only if none was sent for one less than `gap` ago (at least
    /// [`REJECT_GAP`] unless the host knows a longer round trip).
    pub const fn set_reject_gap(&mut self, gap: u64) {
        self.reject_gap = gap;
    }

    /// Whether a prekey reject was taken since the last call: the responder does not hold the prekey, so the host
    /// should not try the short Initial first on a later dial to it.
    pub const fn take_prekey_rejected(&mut self) -> bool {
        let news = self.reject_news;
        self.reject_news = false;
        news
    }

    fn short_ok(&self, now: u64) -> bool {
        now < self.short_until
    }

    /// Whether the first Initial of a full handshake is the short one: the responder is known to cache the prekey
    /// and the host allows short Initials now. One that follows a rejected Hello is started the same way; one that follows
    /// an unanswered Hello starts with the full Initial.
    fn short_first(&self, now: u64) -> bool {
        self.cached && self.short_ok(now)
    }

    /// The host's loss timer fired: queue the outstanding flight again. A resent Initial is the short one while the
    /// host allows it ([`Initiator::set_short_until`]), whichever form the first send had, except on the sends 3, 6, 9
    /// and so on, which carry the full prekey, and except while a late resume Reply may still come: only the full one
    /// is long enough to have a responder that resumed send that Reply again. A resume Hello that reaches
    /// [`RESUME_TRIES`] sends is not sent again: an Initial under the same destination id takes its place, and a late
    /// resume Reply still completes the resumed session. Once the Finish has gone out it is queued again until
    /// [`Initiator::shed`].
    ///
    /// # Errors
    /// [`Failure::Randomness`] if the fallback needs the generator and it refuses.
    pub fn retransmit<P: Provider>(&mut self, env: &mut Env<'_, P>) -> Result<(), Failure> {
        let result = match self.state {
            State::Reply { .. } => {
                self.sends = self.sends.saturating_add(1);
                let full = self.sends.is_multiple_of(FULL_EVERY) || self.late.is_some() || !self.short_ok(env.now);
                self.write_initial(full)
            }
            State::Resume { .. } => {
                self.sends = self.sends.saturating_add(1);
                if self.sends >= RESUME_TRIES {
                    self.fall_back(env)
                } else {
                    self.out.resend();
                    Ok(())
                }
            }
            State::Done => {
                self.sends = self.sends.saturating_add(1);
                self.out.resend();
                Ok(())
            }
            State::Decap { .. } | State::Sign { .. } | State::Failed => Ok(()),
        };
        self.settle(result)
    }

    /// Release what the handshake no longer needs once the transport knows the peer has the session (it received a
    /// 1-RTT packet): the Finish that could be sent again, and the copy of the Reply.
    pub fn shed(&mut self) {
        self.out.clear_message();
        self.inbuf.zeroize();
        self.inlen = 0;
        self.late = None;
    }

    /// End the handshake, wherever it stands: like [`Initiator::shed`], and every secret of the key exchange and every
    /// output still queued is wiped, so the machine may be kept to be written over by the next one. One that did not
    /// establish takes nothing any more.
    pub fn end(&mut self) {
        self.shed();
        self.out.discard();
        self.seed = Secret::new([0; 32]);
        if !matches!(self.state, State::Done) {
            self.state = State::Failed;
        }
    }

    fn settle(&mut self, result: Result<(), Failure>) -> Result<(), Failure> {
        if let Err(f) = result
            && f.is_fatal()
        {
            self.state = State::Failed;
            self.out.fail(f);
        }
        result
    }

    fn dispatch<P: Provider>(&mut self, env: &mut Env<'_, P>, input: &[u8]) -> Result<(), Failure> {
        match MessageType::of(input).map_err(Failure::Malformed)? {
            MessageType::Reply => self.on_reply(env, input),
            MessageType::PrekeyReject => self.on_prekey_reject(env.now, input),
            MessageType::ResumeReply => self.on_resume_reply(env, input),
            MessageType::ResumeReject => self.on_resume_reject(env, input),
            _ => Err(Failure::UnexpectedMessage),
        }
    }

    fn dispatch_key<P: Provider>(&mut self, env: &mut Env<'_, P>, resp: KeyResponse<'_>) -> Result<(), Failure> {
        let fits = matches!(
            (self.out.pending(), &resp),
            (Some(Pending::Decap { .. }), KeyResponse::SharedSecret(_))
                | (Some(Pending::Sign { .. }), KeyResponse::Signature(_))
                | (Some(_), KeyResponse::Failed)
        );
        if !fits {
            return Err(Failure::UnexpectedKeyResponse);
        }
        self.out.take_request();
        match resp {
            KeyResponse::SharedSecret(ss_k) => self.on_decapsulated(env, &ss_k),
            KeyResponse::Signature(sig) => self.on_signed(env, sig),
            KeyResponse::Failed => Err(Failure::KeyOperation),
        }
    }

    /// Fresh destination connection id (unless `keep_dcid`) and ephemeral key.
    fn fresh_ephemeral<P: Provider>(&mut self, env: &mut Env<'_, P>, keep_dcid: bool) -> Result<(), Failure> {
        if !keep_dcid {
            self.dcid = ConnId::new(&env.random::<16>()?).ok_or(Failure::InvalidParameter)?;
        }
        let mut seed = env.random::<32>()?;
        let p = env.provider;
        self.e = p.x25519_public(&p.x25519_secret(&seed));
        self.seed = Secret::new(seed);
        seed.zeroize();
        Ok(())
    }

    /// Start (or restart) a full handshake with the short or the full Initial. `keep_dcid` keeps the destination id
    /// of the Hello it replaces, so the Initial reaches the responder's session if the Hello got through.
    fn begin_full<P: Provider>(&mut self, env: &mut Env<'_, P>, short: bool, keep_dcid: bool) -> Result<(), Failure> {
        self.fresh_ephemeral(env, keep_dcid)?;
        self.th = initial_transcript(&InitialFields {
            version: VERSION,
            dcid: &self.dcid,
            scid: &self.scid,
            alpn: self.alpn.as_bytes(),
            offer: self.offer,
            e: &self.e,
            prekey_hash: &self.prekey.hash,
            credit: &self.credit,
        });
        self.sends = 1;
        self.write_initial(!short)?;
        self.state = State::Reply {
            echo: echo(&self.th.snapshot()),
        };
        Ok(())
    }

    fn write_initial(&mut self, full: bool) -> Result<(), Failure> {
        let (prekey, form) = if full {
            (PrekeyField::Full(&self.prekey.encaps_key), InitialForm::Full)
        } else {
            (PrekeyField::Hash(&self.prekey.hash), InitialForm::Short)
        };
        let initial = Initial {
            version: VERSION,
            dcid: self.dcid,
            scid: self.scid,
            alpn: self.alpn.as_bytes(),
            aead_offer: self.offer,
            e: self.e,
            prekey,
            credit: self.credit,
        };
        self.out
            .build(min_initial_len(form, self.peer.alg), |w| initial.write(w))
    }

    /// Start a resumption with `ticket`: queue the Hello and, when early data is on, the 0-RTT keys.
    fn begin_resume<P: Provider>(&mut self, env: &mut Env<'_, P>, ticket: &Ticket) -> Result<(), Failure> {
        self.fresh_ephemeral(env, false)?;
        let kem = [Secret::new(env.random()?), Secret::new(env.random()?)];
        let (_, ek) = env.provider.kem_keygen(kem[0].expose(), kem[1].expose());
        let ek = env.provider.kem_encaps_key_bytes(&ek);
        let th = hello_transcript(&HelloFields {
            version: VERSION,
            alpn: self.alpn.as_bytes(),
            dcid: &self.dcid,
            scid: &self.scid,
            aead: ticket.aead,
            tid: &ticket.tid,
            e: &self.e,
            ek: &ek,
            credit: &self.credit,
        });
        let th_hello = th.snapshot();
        let binder = binder(&ticket.psk, &th_hello);
        let hello = ResumeHello {
            version: VERSION,
            dcid: self.dcid,
            scid: self.scid,
            alpn: self.alpn.as_bytes(),
            aead: ticket.aead,
            tid: ticket.tid,
            e: self.e,
            ek: &ek,
            binder,
            credit: self.credit,
        };
        self.sends = 1;
        self.out.build(0, |w| hello.write(w))?;
        let ck_psk = psk_chain(&ticket.psk);
        self.out.early = self.early_data.then(|| EarlyKeys {
            aead: ticket.aead,
            secret: early_secret(&ck_psk, &th_hello),
        });
        self.th = th;
        self.state = State::Resume {
            hello: SentHello {
                ck_psk,
                aead: ticket.aead,
                binder,
                x25519: self.seed.clone(),
                kem,
                remembered: ticket.credit,
                resume_until: ticket.expiry,
            },
            echo: echo(&th_hello),
        };
        Ok(())
    }

    fn on_prekey_reject(&mut self, now: u64, input: &[u8]) -> Result<(), Failure> {
        let State::Reply { echo } = self.state else {
            return Err(Failure::UnexpectedMessage);
        };
        let reject = Reject::parse(input, MessageType::PrekeyReject).map_err(Failure::Malformed)?;
        if !ct_eq(&reject.echo, &echo) {
            return Err(Failure::UnexpectedMessage);
        }
        self.reject_news = true;
        if self
            .rejected_at
            .is_none_or(|t| now.saturating_sub(t) >= self.reject_gap)
        {
            self.rejected_at = Some(now);
            self.write_initial(true)?;
        }
        Ok(())
    }

    fn on_resume_reject<P: Provider>(&mut self, env: &mut Env<'_, P>, input: &[u8]) -> Result<(), Failure> {
        let State::Resume { echo, .. } = self.state else {
            return Err(Failure::UnexpectedMessage);
        };
        let reject = Reject::parse(input, MessageType::ResumeReject).map_err(Failure::Malformed)?;
        if !ct_eq(&reject.echo, &echo) {
            return Err(Failure::UnexpectedMessage);
        }
        self.out.early = None;
        self.late = None;
        let short = self.short_first(env.now);
        self.begin_full(env, short, false)?;
        self.out.set_resume_rejected();
        Ok(())
    }

    /// The Hello went unanswered: queue the full Initial under the same destination id and keep what a late resume
    /// Reply needs. The caller is told, as for a reject, so it sends its early data again under the 1-RTT keys.
    ///
    /// The full Initial, also for a responder that caches the prekey: one that took the Hello sends its Reply again for
    /// an Initial of at least a third of its size ([`crate::responder::RESEND_FACTOR`]), and the short one is smaller.
    fn fall_back<P: Provider>(&mut self, env: &mut Env<'_, P>) -> Result<(), Failure> {
        let State::Resume { hello, .. } = mem::replace(&mut self.state, State::Failed) else {
            return Err(Failure::UnexpectedMessage);
        };
        self.late = Some(Late {
            hello,
            th: mem::take(&mut self.th),
        });
        self.begin_full(env, false, true)?;
        self.out.set_resume_rejected();
        Ok(())
    }

    fn on_reply<P: Provider>(&mut self, env: &mut Env<'_, P>, input: &[u8]) -> Result<(), Failure> {
        if !matches!(self.state, State::Reply { .. }) {
            return Err(Failure::UnexpectedMessage);
        }
        let reply = Reply::parse(input).map_err(Failure::Malformed)?;
        let State::Reply { echo } = self.state else {
            return Err(Failure::UnexpectedMessage);
        };
        // Not authenticated yet: a Reply that fails a check here is dropped (see the module documentation).
        if !self.offer.contains(reply.aead) {
            return Err(Failure::Authentication);
        }
        let p = env.provider;
        let ss_x = p
            .x25519_dh(&p.x25519_secret(self.seed.expose()), &reply.e)
            .map_err(|_| Failure::Authentication)?;
        self.inbuf
            .get_mut(..input.len())
            .ok_or(Failure::Authentication)?
            .copy_from_slice(input);
        self.inlen = input.len();
        self.back_th = self.th.clone();
        absorb_reply(&mut self.th, &reply.scid, reply.aead, &reply.e, reply.ct);
        self.out.set_request(Pending::Decap {
            key: self.prekey.handle,
            ct: *reply.ct,
        });
        self.state = State::Decap {
            aead: reply.aead,
            th1: self.th.snapshot(),
            ss_x,
            back: echo,
        };
        Ok(())
    }

    fn on_decapsulated<P: Provider>(&mut self, env: &mut Env<'_, P>, ss_k: &Secret<32>) -> Result<(), Failure> {
        let State::Decap { aead, th1, ss_x, back } = mem::replace(&mut self.state, State::Failed) else {
            return Err(Failure::UnexpectedKeyResponse);
        };
        let hs = handshake_keys(ss_k, &ss_x, &th1);
        let Ok(credit) = self.authenticate_reply(env.provider, aead, &hs.responder, &th1) else {
            // A damaged or forged Reply proves nothing: drop it and wait for the next one.
            self.th = self.back_th.clone();
            self.state = State::Reply { echo: back };
            self.inbuf.zeroize();
            self.inlen = 0;
            return Err(Failure::Authentication);
        };
        self.peer_credit = credit;
        let th3 = self.th.snapshot();
        absorb_identity(&mut self.th, self.identity.alg(), self.identity.public_key());
        self.out.set_request(Pending::Sign {
            key: self.identity.key(),
            alg: self.identity.alg(),
            msg: signature_message(labels::SIGNATURE_INITIATOR, &self.th.snapshot()),
        });
        self.state = State::Sign {
            aead,
            hs: hs.initiator,
            ck1: hs.ck1,
            th3,
        };
        Ok(())
    }

    /// The checks that authenticate the held Reply: its sealed block opens under the responder's handshake secret
    /// `key`, holds the dialed node's identity and a credit record, and the signature over the transcript verifies
    /// under that identity. On success the transcript holds the identity, the credit record and the signature, and the
    /// responder's credit record is returned. A failure is never fatal: the caller drops the Reply and restores the
    /// transcript (the reasons stay here for reading, the caller reports them all as [`Failure::Authentication`]).
    fn authenticate_reply<P: Provider>(
        &mut self,
        p: &P,
        aead: Aead,
        key: &Secret<32>,
        th1: &[u8; 32],
    ) -> Result<CreditRecord, Failure> {
        let reply = Reply::parse(self.inbuf.get(..self.inlen).unwrap_or_default()).map_err(Failure::BadPayload)?;
        let opened = open_handshake(p, aead, key, th1, reply.sealed)?;
        let ids = IdSig::parse(opened.as_slice(), true).map_err(Failure::BadPayload)?;
        let responder = NodeId::from_public(ids.alg, ids.public_key).map_err(|_| Failure::InvalidPeerKey)?;
        if responder != self.peer {
            return Err(Failure::WrongPeer);
        }
        absorb_identity(&mut self.th, ids.alg, ids.public_key);
        let credit = ids
            .credit
            .ok_or(Failure::BadPayload(WireError::Unexpected("credit record")))?;
        absorb_credit(&mut self.th, credit);
        let th2 = self.th.snapshot();
        verify(
            ids.alg,
            ids.public_key,
            &signature_message(labels::SIGNATURE_RESPONDER, &th2),
            ids.signature,
        )
        .map_err(|_| Failure::BadSignature)?;
        self.th.absorb("sig", ids.signature);
        Ok(credit)
    }

    fn on_signed<P: Provider>(&mut self, env: &mut Env<'_, P>, signature: &[u8]) -> Result<(), Failure> {
        let State::Sign { aead, hs, ck1, th3 } = mem::replace(&mut self.state, State::Failed) else {
            return Err(Failure::UnexpectedKeyResponse);
        };
        if signature.len() != self.identity.alg().signature_len() {
            return Err(Failure::KeyOperation);
        }
        let sealed = seal_id_sig(
            env.provider,
            aead,
            &hs,
            &th3,
            (self.identity.alg(), self.identity.public_key()),
            signature,
            None,
        )?;
        self.th.absorb("sig", signature);
        let secrets = application_secrets(&ck1, &self.th.snapshot());
        self.out.build(0, |w| {
            Finish {
                sealed: sealed.as_slice(),
            }
            .write(w)
        })?;
        self.out.established = Some(Established {
            peer: self.peer,
            alpn: self.alpn,
            traffic: Traffic {
                aead,
                send: secrets.initiator,
                recv: secrets.responder,
            },
            resume: secrets.resume,
            tickets: TicketBatch::new(),
            resumed: false,
            peer_credit: self.peer_credit,
            local_credit: self.credit,
            remembered_credit: CreditRecord::NONE,
            resume_until: resume_until(env.now, self.ticket_lifetime_s),
            cid_secret: secrets.cid,
        });
        // A late resume Reply is not taken any more.
        self.late = None;
        self.inbuf.zeroize();
        self.inlen = 0;
        self.state = State::Done;
        Ok(())
    }

    fn on_resume_reply<P: Provider>(&mut self, env: &mut Env<'_, P>, input: &[u8]) -> Result<(), Failure> {
        let reply = ResumeReply::parse(input).map_err(Failure::Malformed)?;
        // A Hello given up for a full handshake may still be answered: its Reply counts if it authenticates against
        // that Hello's own transcript.
        let (hello, th) = match (&self.state, &self.late) {
            (State::Resume { hello, .. }, _) => (hello, &self.th),
            (State::Reply { .. } | State::Decap { .. } | State::Sign { .. }, Some(late)) => (&late.hello, &late.th),
            _ => return Err(Failure::UnexpectedMessage),
        };
        // A Reply that does not confirm is dropped, whatever check refused it, and changes nothing.
        let secrets = open_resume_reply(env, hello, th.clone(), &reply).map_err(|_| Failure::Authentication)?;
        self.out.established = Some(Established {
            peer: self.peer,
            alpn: self.alpn,
            traffic: Traffic {
                aead: hello.aead,
                send: secrets.initiator,
                recv: secrets.responder,
            },
            resume: secrets.resume,
            tickets: reply.tickets,
            resumed: true,
            peer_credit: reply.credit,
            local_credit: self.credit,
            remembered_credit: hello.remembered,
            resume_until: hello.resume_until,
            cid_secret: secrets.cid,
        });
        self.late = None;
        self.out.take_request();
        // The Hello was answered: a later loss timer has nothing to send again.
        self.out.clear_message();
        self.inbuf.zeroize();
        self.inlen = 0;
        self.state = State::Done;
        Ok(())
    }
}

/// Derive the session secrets of a resumption from the Reply to `hello`, whose transcript is `th`, and check the
/// confirmation tag.
fn open_resume_reply<P: Provider>(
    env: &Env<'_, P>,
    hello: &SentHello,
    mut th: Transcript,
    reply: &ResumeReply<'_>,
) -> Result<AppSecrets, Failure> {
    let p = env.provider;
    let ss_x = p
        .x25519_dh(&p.x25519_secret(hello.x25519.expose()), &reply.e)
        .map_err(|_| Failure::InvalidPeerKey)?;
    let (dk, _) = p.kem_keygen(hello.kem[0].expose(), hello.kem[1].expose());
    let ss_k = p.kem_decapsulate(&dk, &p.kem_ciphertext(reply.ct)?)?;
    absorb_resume_reply(&mut th, &hello.binder, &reply.scid, &reply.e, reply.ct, reply.credit);
    let ck1 = mix_shared(&hello.ck_psk, &ss_k, &ss_x);
    let secrets = application_secrets(&ck1, &th.snapshot());
    let mut tickets = [0u8; 81];
    let n = reply.tickets.encode(&mut tickets).map_err(Failure::BadPayload)?;
    let expected = confirmation(&secrets.confirm, &mut th, tickets.get(..n).unwrap_or_default());
    if ct_eq(&expected, &reply.confirm) {
        Ok(secrets)
    } else {
        Err(Failure::Authentication)
    }
}
