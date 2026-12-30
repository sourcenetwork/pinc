//! The bounded ring of sent packets.
//!
//! Slots are kept in send order, so packet numbers increase from head to tail and a lookup is a binary search. A slot
//! is in flight, declared lost (kept as a ghost so a late acknowledgement can still be recognised) or done. Done slots
//! at the head are dropped at once; ghosts at the head are dropped once older than [`GHOST_RETENTION`] or when the ring needs
//! the room. At most [`MAX_GHOSTS`] ghosts are kept. A ring full of packets still in flight refuses new ones.
//!
//! The slots are a [`Lazy`] table: with `alloc` the room for all of them is reserved and a slot is written the first
//! time the ring reaches it, so a connection that never has many packets in flight never touches most of the memory.
//! An empty ring starts again at the first slot to keep the written part small.
//!
//! Only packets that need an acknowledgement and count toward bytes in flight are recorded here: acknowledgement-only
//! packets and probes are not.

use super::SECOND;
use super::frame_ref::{FrameRef, FrameRefs};
use crate::stream::lazy::{Blank, Lazy};

/// The packets in flight a connection of the facade can track unless its build sets fewer: 8,192 packets of 1,452
/// bytes are 11.9 MB, the window of a 1 Gbit/s path of 95 ms (a 150 ms path holds 200 Mbit/s). The window the
/// congestion controller grants bounds the packets in flight first; this table is the ceiling behind it. With `alloc`
/// the room is reserved and a record is written only as far as the ring reaches, so a connection that never has many
/// packets in flight touches few.
///
/// A table of `N` records lets `N` packets fly at once, so a connection moves at most `N` datagrams a round trip,
/// and takes `N *` [`SENT_RECORD_BYTES`] bytes. A table smaller than the window slows the sender: it waits for a
/// record and drops none.
pub const SENT_PACKETS: usize = 8192;

/// The bytes one record of the table of sent packets takes: a ring of `N` takes `N` times this, reserved with `alloc`
/// and a plain array without it. 240 on every target the crates build for.
pub const SENT_RECORD_BYTES: usize = core::mem::size_of::<Slot>();
const _: () = assert!(SENT_RECORD_BYTES == 240);

/// How long a packet declared lost stays recognisable to a late acknowledgement (2 s).
pub(crate) const GHOST_RETENTION: u64 = 2 * SECOND;
/// The most ghosts kept; the oldest go first.
pub(crate) const MAX_GHOSTS: usize = 200;

/// Whether a frame is kept by a ghost: stream data with at least one byte and no stream end. A packet with no such
/// frame leaves no ghost, so a late acknowledgement of it acts on nothing.
pub(crate) const fn is_ghost_data(f: &FrameRef) -> bool {
    matches!(f, FrameRef::Stream { len, fin: false, .. } if *len > 0)
}

/// A packet handed to [`super::Recovery::on_packet_sent`]. Every recorded packet is ack-eliciting and counts toward
/// bytes in flight.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Sent {
    /// The packet number; strictly above every earlier one.
    pub pn: u64,
    /// The send time.
    pub time: u64,
    /// The datagram size in bytes.
    pub size: u32,
    /// The path the packet left on.
    pub path: u8,
    /// Whether this is a repair packet: its loss is neither retransmitted nor a congestion signal.
    pub is_repair: bool,
    /// Whether this is a path MTU probe: its loss is not a congestion signal.
    pub is_mtu_probe: bool,
    /// What the packet carried.
    pub frames: FrameRefs,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum State {
    InFlight,
    /// Declared lost at the given time; a late acknowledgement can still arrive.
    Lost(u64),
    Done,
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct Slot {
    pub(crate) sent: Sent,
    pub(crate) state: State,
}

impl Blank for Slot {
    const BLANK: Self = EMPTY;
}

const EMPTY: Slot = Slot {
    sent: Sent {
        pn: 0,
        time: 0,
        size: 0,
        path: 0,
        is_repair: false,
        is_mtu_probe: false,
        frames: FrameRefs::new(),
    },
    state: State::Done,
};

/// The places a ring starts with.
const FIRST_CAP: usize = 32;

/// A ring of at most `N` sent packets: the table of a connection's packets in flight. A connection is handed one in its
/// [`Resources`](crate::conn::Resources) and gives it back with them, so a new session builds no table.
#[derive(Debug, Clone)]
pub struct SentRing<const N: usize> {
    slots: Lazy<Slot, N>,
    head: usize,
    len: usize,
    /// No slot before this index is in flight. A slot only leaves the in-flight state, so the prefix only grows (until
    /// the head is dropped), and a scan for the oldest packet in flight starts here instead of at the head, however
    /// many acknowledged packets wait behind a ghost.
    lead: usize,
    /// The places the ring wraps at, at most `N`: it starts small and doubles when it is full, so the part of the table
    /// ever written follows the most packets that were in flight at once.
    cap: usize,
}

impl<const N: usize> Default for SentRing<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> SentRing<N> {
    /// The bytes of the room reserved for the `N` packets, all of it written.
    #[cfg(feature = "alloc")]
    pub(crate) const BYTES: usize = N * SENT_RECORD_BYTES;

    /// An empty table.
    pub fn new() -> Self {
        const { assert!(N >= 1 && N <= (1 << 31)) };
        Self {
            slots: Lazy::new(),
            head: 0,
            len: 0,
            lead: 0,
            cap: FIRST_CAP.min(N),
        }
    }

    /// Forget every packet, keeping the room: the table is ready for the next connection.
    pub fn clear(&mut self) {
        self.slots.clear();
        self.head = 0;
        self.len = 0;
        self.lead = 0;
        self.cap = FIRST_CAP.min(N);
    }

    fn phys(&self, i: usize) -> usize {
        (self.head + i) % self.cap
    }

    /// Double the places the full ring wraps at: the packets move to the start of the table in order.
    fn grow(&mut self) -> bool {
        let new = self.cap.saturating_mul(2).min(N);
        let head = self.head;
        let Some(whole) = self.slots.prefix_mut(self.cap) else {
            return false;
        };
        whole.rotate_left(head);
        self.head = 0;
        self.cap = new;
        true
    }

    pub(crate) fn get(&self, i: usize) -> Option<&Slot> {
        if i >= self.len {
            return None;
        }
        self.slots.get(self.phys(i))
    }

    pub(crate) fn get_mut(&mut self, i: usize) -> Option<&mut Slot> {
        if i >= self.len {
            return None;
        }
        let p = self.phys(i);
        self.slots.get_mut(p)
    }

    /// The index of the first slot whose packet number is at least `pn`.
    pub(crate) fn lower_bound(&self, pn: u64) -> usize {
        let (mut lo, mut hi) = (0, self.len);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.get(mid).is_some_and(|s| s.sent.pn < pn) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }

    /// The index before which no packet is in flight.
    pub(crate) fn lead(&mut self) -> usize {
        while self.get(self.lead).is_some_and(|s| s.state != State::InFlight) {
            self.lead += 1;
        }
        self.lead
    }

    /// The index of the oldest packet still in flight.
    pub(crate) fn first_in_flight(&mut self) -> Option<usize> {
        let i = self.lead();
        (i < self.len).then_some(i)
    }

    /// The send time of the newest packet still in flight.
    ///
    /// vertexia: scans back from the tail over acknowledged slots, O(ring) when the head is the only packet in
    /// flight; a cached index would make it O(1) if profiles show it.
    pub(crate) fn newest_in_flight_time(&self) -> Option<u64> {
        (0..self.len)
            .rev()
            .find_map(|i| self.get(i).filter(|s| s.state == State::InFlight).map(|s| s.sent.time))
    }

    /// The packet with number `pn`, if it is still in flight.
    pub(crate) fn in_flight(&self, pn: u64) -> Option<&Sent> {
        let i = self.lower_bound(pn);
        self.get(i)
            .filter(|s| s.sent.pn == pn && s.state == State::InFlight)
            .map(|s| &s.sent)
    }

    fn pop_front(&mut self) {
        if self.len > 0 {
            self.head = if self.len == 1 { 0 } else { (self.head + 1) % self.cap };
            self.len -= 1;
            self.lead = self.lead.saturating_sub(1);
        }
    }

    /// Drop done slots and expired ghosts from the head.
    pub(crate) fn trim(&mut self, now: u64) {
        while let Some(slot) = self.get(0) {
            let drop = match slot.state {
                State::Done => true,
                State::Lost(at) => at.saturating_add(GHOST_RETENTION) < now,
                State::InFlight => false,
            };
            if !drop {
                break;
            }
            self.pop_front();
        }
    }

    /// Whether any packet declared lost is still recognisable to a late acknowledgement.
    pub(crate) fn has_ghost(&self) -> bool {
        (0..self.len).any(|i| self.get(i).is_some_and(|s| matches!(s.state, State::Lost(_))))
    }

    /// Forget the oldest ghosts beyond [`MAX_GHOSTS`].
    pub(crate) fn limit_ghosts(&mut self) {
        let ghosts = (0..self.len)
            .filter(|&i| self.get(i).is_some_and(|s| matches!(s.state, State::Lost(_))))
            .count();
        let mut excess = ghosts.saturating_sub(MAX_GHOSTS);
        for i in 0..self.len {
            if excess == 0 {
                break;
            }
            if let Some(s) = self.get_mut(i).filter(|s| matches!(s.state, State::Lost(_))) {
                s.state = State::Done;
                excess -= 1;
            }
        }
    }

    /// Whether [`Self::push`] would succeed: a free slot, or a head slot that is not in flight.
    pub(crate) fn has_room(&self) -> bool {
        self.len < N || self.get(0).is_some_and(|s| s.state != State::InFlight)
    }

    /// Append a packet. Returns false when the ring is full of packets still in flight.
    pub(crate) fn push(&mut self, sent: Sent) -> bool {
        while self.len == self.cap {
            if self.cap < N && self.grow() {
                continue;
            }
            if self.get(0).is_some_and(|s| s.state == State::InFlight) {
                return false;
            }
            self.pop_front();
        }
        let p = self.phys(self.len);
        if let Some(slot) = self.slots.get_mut(p) {
            *slot = Slot {
                sent,
                state: State::InFlight,
            };
        }
        self.len += 1;
        true
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, reason = "tests assert")]
mod tests {
    use super::*;

    fn sent(pn: u64) -> Sent {
        Sent {
            pn,
            time: pn,
            size: 1200,
            path: 0,
            is_repair: false,
            is_mtu_probe: false,
            frames: FrameRefs::new(),
        }
    }

    /// The oldest packet in flight the slow way.
    fn naive<const N: usize>(r: &SentRing<N>) -> Option<usize> {
        (0..r.len).find(|&i| r.get(i).is_some_and(|s| s.state == State::InFlight))
    }

    /// A random run of pushes, settlements out of order and trims on a ring of `N`: the oldest packet in flight is the
    /// one a scan from the head finds, a push is refused exactly when the ring is full of packets in flight, and
    /// the packets keep their order whatever the ring grew through.
    fn run<const N: usize>() {
        let mut r = SentRing::<N>::new();
        let (mut pn, mut x) = (0u64, 0x2545_f491_4f6c_dd1du64);
        let mut most = 0;
        for step in 0..20_000 {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            match x % 8 {
                0..=3 => {
                    let room = r.len < N || r.get(0).is_some_and(|s| s.state != State::InFlight);
                    assert_eq!(r.push(sent(pn)), room, "step {step}");
                    if room {
                        pn += 1;
                    }
                }
                4 | 5 => {
                    // Settle a slot out of order, as a late or out-of-order acknowledgement does.
                    let i = (x >> 8) as usize % (r.len + 1);
                    if let Some(s) = r.get_mut(i).filter(|s| s.state == State::InFlight) {
                        s.state = if x & 0x100 == 0 { State::Done } else { State::Lost(step) };
                    }
                }
                6 => r.trim(step + 10 * GHOST_RETENTION * u64::from(x & 1 == 0)),
                _ => {
                    // Settle the whole front so that the ring drains now and then.
                    for i in 0..r.len.min(1 + (x >> 8) as usize % 40) {
                        if let Some(s) = r.get_mut(i) {
                            s.state = State::Done;
                        }
                    }
                }
            }
            most = most.max(r.len);
            assert_eq!(r.first_in_flight(), naive(&r), "step {step}");
            assert!(r.lead <= r.len && r.len <= N && r.len <= r.cap);
            assert!(
                (0..r.len).map(|i| r.get(i).map(|s| s.sent.pn)).is_sorted(),
                "step {step}"
            );
        }
        assert!(most > 1, "the run never held two packets");
    }

    #[test]
    fn the_ring_finds_the_oldest_packet_in_flight_refuses_only_when_full_and_keeps_order_through_its_growth() {
        run::<8>();
        run::<100>();
        run::<300>();
    }

    /// The size the docs and the facade state for a record. A change here changes what every connection reserves:
    /// 8,192 records are 1,966,080 bytes.
    #[test]
    fn a_record_of_a_sent_packet_is_240_bytes() {
        assert_eq!(SENT_RECORD_BYTES, 240);
        assert_eq!(SENT_PACKETS * SENT_RECORD_BYTES, 1_966_080);
        #[cfg(feature = "alloc")]
        assert_eq!(SentRing::<16>::BYTES, 16 * 240);
    }

    #[test]
    fn a_ring_that_never_holds_many_packets_writes_few_records_and_a_cleared_ring_starts_small() {
        let mut r = SentRing::<8192>::new();
        for pn in 0..20 {
            assert!(r.push(sent(pn)));
        }
        assert_eq!(r.cap, FIRST_CAP);
        for pn in 20..100 {
            assert!(r.push(sent(pn)));
        }
        assert_eq!(r.cap, 128);
        r.clear();
        assert_eq!((r.cap, r.len, r.head), (FIRST_CAP, 0, 0));
    }
}
