//! Address validation that keeps no state: the retry token.
//!
//! A first flight that the half-open cap refuses is answered with a retry packet ([`LongType::Retry`]) instead of
//! silence. Its token is the second it was made (4 bytes, big-endian) and a 16-byte tag: the BLAKE3 keyed hash, under
//! a key the endpoint draws once at random, of that second, the address the flight came from and the id the dialer
//! chose. The dialer sends its flight again at once behind the token. A token whose tag matches for that flight's
//! address and id, and which is at most [`TOKEN_LIFE_S`] seconds old, shows that the address hears this endpoint, so
//! `rx.rs` admits the flight past the cap and leaves it out of the count, as it does a resumption. The session is
//! still unauthenticated: it lives `HALF_OPEN_LIFE` and takes a slot of the table, which bounds it.
//!
//! A flight behind a token that opens but cannot be admitted now (the sessions behind tokens are at their bound, or the
//! pace of token admissions is spent, see `rx.rs`) waits instead of being refused: its address and ids go to a queue
//! of at most [`TOKEN_WAIT`] entries, made at setup. As the bound and the pace allow, the oldest waiting dialer gets a
//! new retry and a promise: its flight behind that retry is admitted when it comes (within [`PROMISE_LIFE`]), ahead
//! of any other, so it sends its flight again at once instead of waiting out its own resend timer. An entry older than
//! [`TOKEN_LIFE_S`] is dropped unserved (its dialer has resent by then).
//!
//! Share of an address: while the queue has room any address may wait. A full queue takes a newcomer only by evicting
//! the newest entry of the address that holds the most, and only while that address holds at least two more than the
//! newcomer's: so one host's burst may use the whole queue while it is alone, and every other host that comes gets
//! places taken back from it until the shares are level. A newcomer the rule refuses is refused. An address is an IPv4
//! address (any port) or an IPv6 /64, the least a host is given: one holder of a /64 has as many addresses as it likes.
//!
//! Invariants: nothing is held per peer but the waiting queue's entries and the promises. A retry waits in a ring of at
//! most [`RETRIES`] entries until `poll_transmit` sends it through the ledger, which keeps what an address is sent
//! within three times what it sent; a full ring takes no more, and that dialer resends on its own timer. The key is drawn the first time the cap refuses a flight,
//! so an endpoint that never reaches its cap draws nothing; while no key is drawn (or the randomness failed) no retry
//! is sent and no token opens.

use core::net::SocketAddr;

use pinc_crypto::{Drbg, ct_eq, extract};
use pinc_security::ConnId;
use pinc_transport::packet::{LongHeader, LongType, RETRY_TOKEN_LEN};
use pinc_wire::Writer;

// vertexia: the reference model has no retry: a first flight past `MAX_UNAUTH` is dropped in silence and the dialer
// resends on its own timer, and the paper names this ("no token to issue, keep or check"). This is a deliberate
// departure (pinc#157): a third long packet type, `LongType::Retry`, whose 20-byte token lets a burst past the cap come
// back at once. An endpoint without it drops the packet as malformed and its dialer resends on its timer, as before.
// Upgrade path: none needed; the token is checked only by the endpoint that made it.
/// The most retries waiting to be sent (`PINC_RETRIES` in the build, see [`sizes`](crate::sizes)).
pub const RETRIES: usize = crate::sizes::size!("PINC_RETRIES", 32, 1);
/// The most dialers waiting to be admitted behind their token (`PINC_TOKEN_WAIT`): by default twice the token bound,
/// so a burst past the half-open cap that a host's accept room lets in waits whole.
pub const TOKEN_WAIT: usize = crate::sizes::size!("PINC_TOKEN_WAIT", 2 * crate::rx::MAX_TOKEN_HALF_OPEN, 1);
/// The most served dialers whose flight is still to come (`PINC_PROMISES`): by default one per retry the ring holds.
pub const PROMISES: usize = crate::sizes::size!("PINC_PROMISES", RETRIES, 1);
/// How long a promise holds its place: 1 s, past the round trip of the retry on any path a handshake completes on.
pub const PROMISE_LIFE: u64 = 1_000_000_000;
/// How long a token opens after the second it was made, in seconds.
pub const TOKEN_LIFE_S: u32 = 10;
/// The bytes of the tag.
const TAG_LEN: usize = 16;
/// The bytes of the made-at second.
const AT_LEN: usize = RETRY_TOKEN_LEN - TAG_LEN;

/// A retry to send: from where to where, the ids it names and the second its token is made at.
#[derive(Debug, Clone, Copy)]
struct Pending {
    local: SocketAddr,
    remote: SocketAddr,
    /// The dialer's own id, the retry's destination.
    dcid: ConnId,
    /// The id the dialer chose for this endpoint.
    odcid: ConnId,
    at: u32,
}

/// What became of a dialer sent to the token queue.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Wait {
    /// It waited already.
    Already,
    /// It waits now.
    Queued,
    /// It waits now, in the place of another address's newest entry.
    Evicted,
    /// The queue is full and its address may take no place from another.
    Refused,
}

/// A dialer waiting behind its token, with the order it came in and how many entries its IP holds.
type Waiting = Option<(Pending, u64, u16)>;

/// The waiting queue's [`TOKEN_WAIT`] entries. With `alloc` they are on the heap, made once at setup: inline they would
/// make every endpoint about 32 KB larger, a third of its size.
#[cfg(feature = "alloc")]
type WaitQueue = alloc::boxed::Box<[Waiting]>;
/// The waiting queue's [`TOKEN_WAIT`] entries, inline in an endpoint built without `alloc`.
#[cfg(not(feature = "alloc"))]
type WaitQueue = [Waiting; TOKEN_WAIT];

/// The key and the retries waiting to leave, oldest at `head`.
pub(crate) struct Retries {
    key: Option<[u8; 32]>,
    ring: [Option<Pending>; RETRIES],
    head: usize,
    len: usize,
    /// The dialers waiting to be admitted behind their token, each with the order it came in and how many entries its
    /// IP holds (kept on every change, so the share rule reads it without a count).
    wait: WaitQueue,
    wlen: usize,
    wseq: u64,
    /// The served dialers whose flight is still to come: address, id and the end of the promise.
    promised: [Option<(SocketAddr, ConnId, u64)>; PROMISES],
}

/// The second of the endpoint's clock `now` (nanoseconds), wrapping every 136 years.
#[allow(
    clippy::cast_possible_truncation,
    reason = "the second wraps on purpose; a token lives seconds"
)]
const fn second(now: u64) -> u32 {
    (now / 1_000_000_000) as u32
}

/// The address whose share of the queue an entry from `remote` counts in: the IPv4 address, or the /64 of an IPv6 one.
fn share_of(remote: &SocketAddr) -> [u8; 9] {
    let (family, octets) = match remote {
        SocketAddr::V4(a) => (4, a.ip().to_ipv6_mapped().octets()),
        SocketAddr::V6(a) => (6, a.ip().octets()),
    };
    // The mapped IPv4 address is in the low half; an IPv6 /64 is the high half.
    let (high, low) = octets.split_at(8);
    let mut k = [family; 9];
    for (d, s) in k.iter_mut().skip(1).zip(if family == 4 { low } else { high }) {
        *d = *s;
    }
    k
}

/// The tag of a token made at second `at` for a flight from `remote` naming `odcid` (`None` only if the fields did not
/// fit, which no id of at most 20 bytes does).
fn tag(key: &[u8; 32], at: u32, remote: &SocketAddr, odcid: &ConnId) -> Option<[u8; TAG_LEN]> {
    // 4 + 1 + 16 + 2 + 1 + 20 bytes at most; the family byte and the id's length keep the fields apart.
    let mut m = [0u8; 48];
    let mut w = Writer::new(&mut m);
    let (family, ip) = match remote {
        SocketAddr::V4(a) => (4, a.ip().to_ipv6_mapped().octets()),
        SocketAddr::V6(a) => (6, a.ip().octets()),
    };
    let id = odcid.as_bytes();
    let ok = w.put_slice(&at.to_be_bytes()).is_ok()
        && w.put_u8(family).is_ok()
        && w.put_slice(&ip).is_ok()
        && w.put_slice(&remote.port().to_be_bytes()).is_ok()
        && u8::try_from(id.len()).is_ok_and(|n| w.put_u8(n).is_ok())
        && w.put_slice(id).is_ok();
    if !ok {
        return None;
    }
    let mut out = [0u8; TAG_LEN];
    for (o, b) in out.iter_mut().zip(extract(key, w.written())) {
        *o = b;
    }
    Some(out)
}

impl Retries {
    /// No key and no retry waiting; the waiting queue's [`TOKEN_WAIT`] entries are made here, all empty.
    pub(crate) fn new() -> Self {
        Self {
            key: None,
            ring: [None; RETRIES],
            head: 0,
            len: 0,
            #[cfg(feature = "alloc")]
            wait: alloc::vec![None; TOKEN_WAIT].into_boxed_slice(),
            #[cfg(not(feature = "alloc"))]
            wait: [None; TOKEN_WAIT],
            wlen: 0,
            wseq: 0,
            promised: [None; PROMISES],
        }
    }

    /// Draw the key from `drbg` if there is none yet. Returns whether there is one.
    pub(crate) fn keyed(&mut self, drbg: &mut Drbg) -> bool {
        if self.key.is_none() {
            let mut k = [0u8; 32];
            self.key = drbg.fill(&mut k).is_ok().then_some(k);
        }
        self.key.is_some()
    }

    /// Whether the ring takes no more retries until one is sent.
    pub(crate) const fn full(&self) -> bool {
        self.len == RETRIES
    }

    /// How many retries wait.
    pub(crate) const fn waiting(&self) -> usize {
        self.len
    }

    /// Queue a retry for a first flight that came from `remote` to `local` with the dialer's id `dcid` and the id it
    /// chose, `odcid`. Returns whether it was queued: not with no key or a full ring.
    pub(crate) fn push(
        &mut self,
        now: u64,
        local: SocketAddr,
        remote: SocketAddr,
        dcid: ConnId,
        odcid: ConnId,
    ) -> bool {
        if self.key.is_none() || self.full() {
            return false;
        }
        let at = (self.head + self.len) % RETRIES;
        let Some(cell) = self.ring.get_mut(at) else {
            return false;
        };
        *cell = Some(Pending {
            local,
            remote,
            dcid,
            odcid,
            at: second(now),
        });
        self.len += 1;
        true
    }

    /// Write the oldest waiting retry into `out` and take it off the ring: its local and remote address and its
    /// length. `None` when none waits or `out` cannot hold it (it is dropped then; the dialer resends).
    pub(crate) fn pop(&mut self, out: &mut [u8]) -> Option<(SocketAddr, SocketAddr, usize)> {
        if self.len == 0 {
            return None;
        }
        let p = self.ring.get_mut(self.head).and_then(Option::take);
        self.head = (self.head + 1) % RETRIES;
        self.len -= 1;
        let (p, key) = (p?, self.key.as_ref()?);
        let mut token = [0u8; RETRY_TOKEN_LEN];
        let (at, t) = token.split_at_mut(AT_LEN);
        at.copy_from_slice(&p.at.to_be_bytes());
        t.copy_from_slice(&tag(key, p.at, &p.remote, &p.odcid)?);
        let header = LongHeader {
            ty: LongType::Retry,
            dcid: p.dcid,
            scid: p.odcid,
            body_len: RETRY_TOKEN_LEN,
        };
        let mut w = Writer::new(out);
        (header.write(&mut w, 0).is_ok() && w.put_slice(&token).is_ok()).then(|| (p.local, p.remote, w.written().len()))
    }

    /// How many dialers wait to be admitted behind their token.
    pub(crate) const fn token_waiting(&self) -> usize {
        self.wlen
    }

    /// Queue a dialer whose flight behind an opened token cannot be admitted now: from `remote` to `local`, its own id
    /// `dcid` and the id it chose, `odcid`. A full queue takes it only by the module's share of an address.
    pub(crate) fn wait(
        &mut self,
        now: u64,
        local: SocketAddr,
        remote: SocketAddr,
        dcid: ConnId,
        odcid: ConnId,
    ) -> Wait {
        let ip = share_of(&remote);
        let (mut own, mut free) = (0u16, None);
        for (k, cell) in self.wait.iter().enumerate() {
            match cell {
                Some((p, _, _)) if p.remote == remote && p.odcid == odcid => return Wait::Already,
                Some((p, _, n)) if share_of(&p.remote) == ip => own = *n,
                Some(_) => {}
                None => free = free.or(Some(k)),
            }
        }
        let evicted = free.is_none();
        let at = if let Some(k) = free {
            k
        } else {
            let Some(k) = self.evictee(own) else {
                return Wait::Refused;
            };
            // The evicted entry is another address's: `most >= own + 2` leaves `own` as it was.
            self.take_waiter(k);
            k
        };
        self.bump(ip, true);
        let Some(cell) = self.wait.get_mut(at) else {
            return Wait::Refused;
        };
        self.wseq += 1;
        *cell = Some((
            Pending {
                local,
                remote,
                dcid,
                odcid,
                at: second(now),
            },
            self.wseq,
            own + 1,
        ));
        self.wlen += 1;
        if evicted { Wait::Evicted } else { Wait::Queued }
    }

    /// Count one entry more (`up`) or less for every waiting entry of address `ip` ([`share_of`]).
    fn bump(&mut self, ip: [u8; 9], up: bool) {
        for (p, _, n) in self.wait.iter_mut().flatten() {
            if share_of(&p.remote) == ip {
                *n = if up { n.saturating_add(1) } else { n.saturating_sub(1) };
            }
        }
    }

    /// Take waiting entry `k` off the queue.
    fn take_waiter(&mut self, k: usize) -> Option<Pending> {
        let (p, _, _) = self.wait.get_mut(k).and_then(Option::take)?;
        self.wlen -= 1;
        self.bump(share_of(&p.remote), false);
        Some(p)
    }

    /// The place a newcomer whose address holds `own` entries takes in a full queue: the newest entry of the address
    /// that holds the most, when that is at least `own + 2`.
    fn evictee(&self, own: u16) -> Option<usize> {
        let entries = || {
            self.wait
                .iter()
                .enumerate()
                .filter_map(|(k, c)| c.as_ref().map(|(p, seq, n)| (k, p, *seq, *n)))
        };
        let (_, top, _, most) = entries().max_by_key(|(_, _, seq, n)| (*n, *seq))?;
        if most < own.saturating_add(2) {
            return None;
        }
        let ip = share_of(&top.remote);
        entries()
            .filter(|(_, p, _, _)| share_of(&p.remote) == ip)
            .max_by_key(|(_, _, seq, _)| *seq)
            .map(|(k, _, _, _)| k)
    }

    /// The pace and the bound let one more dialer in: the oldest waiting one gets a new retry and a promise, while the
    /// retry ring and the promises have room. Entries older than [`TOKEN_LIFE_S`] are dropped on the way. Returns
    /// whether a dialer was served.
    pub(crate) fn serve(&mut self, now: u64) -> bool {
        self.expire_promises(now);
        while self.wlen > 0 && !self.full() {
            let Some(promise) = self.promised.iter().position(Option::is_none) else {
                return false;
            };
            let oldest = self
                .wait
                .iter()
                .enumerate()
                .filter_map(|(k, c)| c.as_ref().map(|(_, seq, _)| (k, *seq)));
            let Some((k, _)) = oldest.min_by_key(|(_, seq)| *seq) else {
                return false;
            };
            let Some(p) = self.take_waiter(k) else { return false };
            if second(now).wrapping_sub(p.at) <= TOKEN_LIFE_S && self.push(now, p.local, p.remote, p.dcid, p.odcid) {
                if let Some(cell) = self.promised.get_mut(promise) {
                    *cell = Some((p.remote, p.odcid, now.saturating_add(PROMISE_LIFE)));
                }
                return true;
            }
        }
        false
    }

    /// Drop the promises whose flight did not come in time.
    pub(crate) fn expire_promises(&mut self, now: u64) {
        for cell in &mut self.promised {
            if cell.is_some_and(|(_, _, until)| until <= now) {
                *cell = None;
            }
        }
    }

    /// How many promises are kept, a lapsed one included until the next serve drops it.
    pub(crate) fn promised(&self) -> usize {
        self.promised.iter().flatten().count()
    }

    /// When the first kept promise lapses.
    pub(crate) fn promise_next(&self) -> Option<u64> {
        self.promised.iter().flatten().map(|(_, _, until)| *until).min()
    }

    /// How many promises hold a place now.
    pub(crate) fn promises(&self, now: u64) -> usize {
        self.promised
            .iter()
            .flatten()
            .filter(|(_, _, until)| *until > now)
            .count()
    }

    /// The flight from `remote` naming `odcid` was promised its place: take the promise. Returns whether it was.
    pub(crate) fn redeem(&mut self, now: u64, remote: &SocketAddr, odcid: &ConnId) -> bool {
        let hit = self
            .promised
            .iter_mut()
            .find(|c| c.is_some_and(|(r, o, until)| r == *remote && o == *odcid && until > now));
        hit.map(Option::take).is_some()
    }

    /// Whether `token` opens for a first flight from `remote` naming `odcid` at `now`: this endpoint's key made it for
    /// that address and id at most [`TOKEN_LIFE_S`] seconds before (a clock that stepped back opens nothing).
    pub(crate) fn opens(&self, now: u64, remote: &SocketAddr, odcid: &ConnId, token: &[u8; RETRY_TOKEN_LEN]) -> bool {
        let Some(key) = self.key.as_ref() else { return false };
        let (at, t) = token.split_at(AT_LEN);
        let Ok(at) = <[u8; AT_LEN]>::try_from(at).map(u32::from_be_bytes) else {
            return false;
        };
        second(now).wrapping_sub(at) <= TOKEN_LIFE_S && tag(key, at, remote, odcid).is_some_and(|want| ct_eq(t, &want))
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used, clippy::indexing_slicing)]

    use super::*;

    const S: u64 = 1_000_000_000;

    fn keyed(seed: u8) -> Retries {
        let mut r = Retries::new();
        assert!(r.keyed(&mut Drbg::new(&[seed; 32])));
        r
    }

    fn ids() -> (ConnId, ConnId) {
        (ConnId::new(&[1, 2, 3, 4]).unwrap(), ConnId::new(&[9; 8]).unwrap())
    }

    fn token_of(r: &mut Retries, now: u64, remote: SocketAddr) -> [u8; RETRY_TOKEN_LEN] {
        let (d, o) = ids();
        assert!(r.push(now, "10.0.0.1:1".parse().unwrap(), remote, d, o));
        let mut out = [0u8; 128];
        let (_, to, n) = r.pop(&mut out).unwrap();
        assert_eq!(to, remote);
        let (h, hl) = LongHeader::parse(&out[..n]).unwrap();
        assert_eq!(
            (h.ty, h.dcid, h.scid, h.body_len),
            (LongType::Retry, d, o, RETRY_TOKEN_LEN)
        );
        out[hl..n].try_into().unwrap()
    }

    #[test]
    fn a_token_opens_for_its_address_and_id_within_its_life_only() {
        let mut r = keyed(5);
        let from: SocketAddr = "10.1.2.3:9000".parse().unwrap();
        let now = 1000 * S;
        let t = token_of(&mut r, now, from);
        let (_, o) = ids();
        assert!(r.opens(now, &from, &o, &t));
        assert!(r.opens(now + u64::from(TOKEN_LIFE_S) * S, &from, &o, &t));
        assert!(
            !r.opens(now + u64::from(TOKEN_LIFE_S + 1) * S, &from, &o, &t),
            "too old"
        );
        assert!(!r.opens(now - S, &from, &o, &t), "made after now");
        assert!(!r.opens(now, &"10.1.2.3:9001".parse().unwrap(), &o, &t), "another port");
        assert!(!r.opens(now, &"10.1.2.4:9000".parse().unwrap(), &o, &t), "another host");
        assert!(!r.opens(now, &from, &ConnId::new(&[8; 8]).unwrap(), &t), "another id");
        let mut bad = t;
        bad[RETRY_TOKEN_LEN - 1] ^= 1;
        assert!(!r.opens(now, &from, &o, &bad), "a changed tag");
        let mut moved = t;
        moved[3] ^= 1;
        assert!(!r.opens(now, &from, &o, &moved), "a changed second");
        assert!(!keyed(6).opens(now, &from, &o, &t), "another endpoint's key");
        assert!(!Retries::new().opens(now, &from, &o, &t), "no key");
    }

    #[test]
    fn the_ring_holds_at_most_its_size_in_order_and_nothing_without_a_key() {
        let (d, o) = ids();
        let here: SocketAddr = "10.0.0.1:1".parse().unwrap();
        let mut r = keyed(5);
        for i in 0..RETRIES {
            assert!(r.push(0, here, ([10, 2, 0, i as u8], 7).into(), d, o));
        }
        assert!(r.full());
        assert!(
            !r.push(0, here, "10.9.9.9:7".parse().unwrap(), d, o),
            "a full ring takes no more"
        );
        let mut out = [0u8; 128];
        for i in 0..RETRIES {
            let (_, to, _) = r.pop(&mut out).unwrap();
            assert_eq!(to, ([10, 2, 0, i as u8], 7).into(), "oldest first");
        }
        assert_eq!((r.waiting(), r.pop(&mut out)), (0, None));
        let mut none = Retries::new();
        assert!(!none.push(0, here, here, d, o));
        assert_eq!(none.waiting(), 0);
    }

    /// One holder of an IPv6 /64 fills the queue from as many of its addresses as there are places: they count as one
    /// address, so a dialer from another network takes a place back from it.
    #[test]
    fn the_addresses_of_one_ipv6_slash_64_share_one_place_in_the_queue() {
        let (d, o) = ids();
        let here: SocketAddr = "[2001:db8:ffff::1]:1".parse().unwrap();
        let mut r = keyed(5);
        for i in 0..TOKEN_WAIT {
            let from = SocketAddr::from((core::net::Ipv6Addr::new(0x2001, 0xdb8, 0, 1, 0, 0, 0, i as u16), 7));
            assert_eq!(r.wait(0, here, from, d, o), Wait::Queued);
        }
        let other: SocketAddr = "[2001:db8:0:2::1]:7".parse().unwrap();
        assert_eq!(
            r.wait(0, here, other, d, o),
            Wait::Evicted,
            "the /64 that holds the queue gives a place back"
        );
        assert_eq!(r.token_waiting(), TOKEN_WAIT);
    }
}
