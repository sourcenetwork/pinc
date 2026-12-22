//! The public bodies of a key roll: the one this side sends and the one it puts together from two REKEY frames.
//!
//! The request and the answer of a roll are longer than the smallest datagram has room for, so each travels in two
//! halves (`pinc_security::keyroll`). [`Bodies`] keeps, in one chunk of the connection's pool, the body this side sends
//! (again) and the halves of the one the peer sends. The chunk is held only while a roll needs it: the first half of a
//! request holds it until the second comes, whether or not the peer ever sends that one, or the connection closes.
//!
//! Invariants: a body is handed on only when both its halves arrived, and both named the same message; a half of
//! another message takes the place of what was there, so at most one message is put together at a time and what a peer
//! can make this side hold is one chunk. The bodies are public: nothing here has to be wiped.

use pinc_security::keyroll::{ANSWER_LEN, REQUEST_LEN, Rekey, RollMessage};

use crate::stream::pool::{BufferPool, CHUNK_SIZE, Chunk};

const _: () = assert!(
    2 * REQUEST_LEN <= CHUNK_SIZE && ANSWER_LEN <= REQUEST_LEN,
    "both bodies fit one chunk"
);

/// The body to send and the body that arrives, in one chunk: the first at the front, the second at `REQUEST_LEN`.
#[derive(Debug, Default)]
pub(super) struct Bodies {
    chunk: Option<Chunk>,
    /// The message whose body is at the front.
    sent: Option<RollMessage>,
    /// The message whose halves arrive, and which of them did.
    coming: Option<(RollMessage, [bool; 2])>,
}

impl Bodies {
    pub(super) const fn new() -> Self {
        Self {
            chunk: None,
            sent: None,
            coming: None,
        }
    }

    /// Whether the body of `m` is held to be sent.
    pub(super) fn sends(&self, m: &RollMessage) -> bool {
        self.sent.as_ref() == Some(m)
    }

    /// The body to send and the body that came, for the roll to read and write; `None` if the pool has no chunk to
    /// spare.
    pub(super) fn open<'p>(
        &mut self,
        pool: &'p mut BufferPool<'_>,
    ) -> Option<(&'p mut [u8; REQUEST_LEN], &'p mut [u8; REQUEST_LEN])> {
        if self.chunk.is_none() {
            self.chunk = pool.alloc_chunk().ok();
        }
        let (sent, rest) = pool.bytes_mut(self.chunk.as_ref()?).split_first_chunk_mut()?;
        Some((sent, rest.first_chunk_mut()?))
    }

    /// The front of the chunk now holds the body of `m`.
    pub(super) const fn set_sent(&mut self, m: RollMessage) {
        self.sent = Some(m);
    }

    /// One half of `m`, to put in a packet; `None` if its body is not held.
    pub(super) fn half<'p>(&self, pool: &'p BufferPool<'_>, m: &RollMessage, second: bool) -> Option<Rekey<'p>> {
        if !self.sends(m) {
            return None;
        }
        m.half(second, pool.bytes(self.chunk.as_ref()?))
    }

    /// Keep a half that arrived. Returns whether it completed its message, whose body is then the second of
    /// [`Self::open`]; the next half begins a new one.
    pub(super) fn take(&mut self, pool: &mut BufferPool<'_>, rekey: &Rekey<'_>) -> bool {
        let (m, half) = (rekey.message(), rekey.half());
        let at = if rekey.is_second() { half.len() } else { 0 };
        let Some(dst) = self
            .open(pool)
            .and_then(|(_, coming)| coming.get_mut(at..at + half.len()))
        else {
            return false;
        };
        dst.copy_from_slice(half);
        let mut have = self
            .coming
            .filter(|(of, _)| *of == m)
            .map_or([false; 2], |(_, have)| have);
        let [first, second] = &mut have;
        *(if rekey.is_second() { second } else { first }) = true;
        let whole = have == [true; 2];
        self.coming = if whole { None } else { Some((m, have)) };
        whole
    }

    /// Give the chunk back, unless it holds a body to send (`sending`) or half of one that arrives.
    pub(super) fn settle(&mut self, pool: &mut BufferPool<'_>, sending: bool) {
        if !sending && self.coming.is_none() {
            self.clear(pool);
        }
    }

    /// Give the chunk back and forget what it held.
    pub(super) fn clear(&mut self, pool: &mut BufferPool<'_>) {
        if let Some(c) = self.chunk.take() {
            pool.free_chunk(c);
        }
        (self.sent, self.coming) = (None, None);
    }
}
