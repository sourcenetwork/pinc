//! The budget of first windows: how many initial windows a responder lets arrive at once (pinc#427).
//!
//! Once a responder answers a first flight, the dialer may send its whole initial window (`INITIAL_CWND`, 44,000
//! bytes) behind its Finish, before any acknowledgement can slow it. A thousand dialers answered within a tenth of a
//! second send 44 MB into one socket, whose receive buffer (212,992 bytes on a stock Linux host) drops what does not
//! fit, the Finishes of the sessions behind them included, and each lost Finish costs its dialer the 999 ms resend.
//! So a responder answers a first flight only while the initial windows of the sessions it answered and has not heard
//! out fit [`EndpointConfig::first_windows`](crate::EndpointConfig::first_windows) together: an answer takes an
//! initial window of the budget, the bytes that arrive on the session give it back, and what is left lapses two
//! answer-to-Finish round trips after the Finish (a dialer with less to send), or two of the node's handshake round
//! trips after the answer ([`FIRST_FLOOR`] before the node has one: one whose Finish never comes, as a flood of first
//! flights, pins the budget no longer). An answer that does not fit waits, in order, for the room to grow: its first
//! flight is kept in its session, so the dialer resends nothing. The budget is sized from the socket's receive buffer
//! when the host gives it, and is never below one initial window.
//!
//! An answer to a first flight from an address nothing validated (no retry token opened for it, no resumption) may
//! reserve only half the budget together with the other unvalidated ones, and at least one window: a flood of spoofed
//! first flights, whose Finishes never come, holds that half until its reservations lapse and no more. An answer behind
//! an opened token or a resumption may use the whole budget and waits in a list of its own, served first: it never
//! waits behind an unvalidated one.
//!
//! Invariants: the reservations sum to at most the budget, and the unvalidated ones to at most its half (at least one
//! window); a session alone is never held (with nothing reserved, the next answer always goes); a validated answer
//! waits only while one more window does not fit the budget; a reservation lives at most `2 x FIRST_LIFE`; the waiting
//! answers are two lists threaded through the table (`Meta::first_next`), so they hold at most one entry per slot and
//! nothing is allocated; an entry whose slot was freed or reused is skipped.
//!
//! Cost: the budget is in bytes that have not arrived, so a burst's first windows arrive at most at the budget per
//! round trip: on a LAN (176,000 bytes per 0.5 ms) nothing a socket drains is held; on a path of 100 ms the sessions of
//! a burst past the fourth start 100 ms apart in groups of four, where without the budget they would all start at once
//! and the receiving socket would drop the windows that did not fit.

use pinc_transport::conn::MIN_MTU;
use pinc_transport::recovery::INITIAL_CWND;

use crate::endpoint::ep_impl;
use crate::slot::{FIRST_ANSWER, FIRST_DONE, FIRST_NONE, FIRST_WAIT, FIRST_WINDOW, NIL};

/// The budget of first windows when the host did not say how large its socket's receive buffer is
/// ([`EndpointConfig::first_windows`](crate::EndpointConfig::first_windows)): four initial windows, 176,000 bytes.
// vertexia: the reference model has no budget of first windows: its initial window is per session and nothing in its
// scenarios admits hundreds of sessions on one socket at once. This is a deliberate departure from the reference
// (pinc#427): it adds a rule for first flights answered together and changes none for a session alone, which is always
// answered at once (with nothing reserved the next answer goes, and the budget is never below one window). The
// dialer's initial window and the Finish resend (`FINISH_FIRST`, `FINISH_SHIFT`, `FINISH_CAP`) stay the reference's.
// Upgrade path: none needed; a host sets 0 for the reference's rule.
pub const FIRST_WINDOWS: u64 = 4 * INITIAL_CWND;

/// The budget of first windows for a socket whose receive buffer is `recv_buffer` bytes, as the system reports it:
/// half of it, as the kernel charges a datagram about twice its bytes, and at least one initial window. Linux's stock
/// 212,992 bytes give 106,496, two windows; the 8 MiB a busy host sets, 95 windows.
pub const fn first_windows_for(recv_buffer: u64) -> u64 {
    let half = recv_buffer / 2;
    if half < INITIAL_CWND { INITIAL_CWND } else { half }
}

/// The longest a reservation lives before the dialer's Finish, and the longest it lives after: 1 s.
pub const FIRST_LIFE: u64 = 1_000_000_000;
/// The shortest a reservation lives after the Finish: 2 ms. A window that left behind its Finish is read after it
/// from the same socket, so 2 ms covers the read of a full budget at 1 Gbit/s (176,000 bytes in 1.4 ms), however short
/// the round trip of a handshake on loopback.
pub const FIRST_FLOOR: u64 = 2_000_000;

ep_impl! {
    /// The budget of first windows in bytes, at least one initial window; 0 when it is off.
    pub(crate) const fn first_cap(&self) -> u64 {
        let b = self.cfg.first_windows;
        if b == 0 { 0 } else if b < INITIAL_CWND { INITIAL_CWND } else { b }
    }

    /// Whether one more initial window fits the budget `cap`, and for an unvalidated answer (`!val`) also the half of
    /// it the unvalidated ones share (at least one window); with nothing reserved there it always does.
    const fn first_fits(&self, cap: u64, val: bool) -> bool {
        let total = self.first_used == 0 || self.first_used.saturating_add(INITIAL_CWND) <= cap;
        let half = if cap / 2 < INITIAL_CWND { INITIAL_CWND } else { cap / 2 };
        total && (val || self.first_unval == 0 || self.first_unval.saturating_add(INITIAL_CWND) <= half)
    }

    /// Whether an answer of kind `val` may go now: one more window fits and no answer it must not overtake waits (a
    /// validated one waits behind validated ones only, an unvalidated one behind both lists).
    const fn first_free_for(&self, cap: u64, val: bool) -> bool {
        self.first_head[0] == NIL && (val || self.first_head[1] == NIL) && self.first_fits(cap, val)
    }

    /// Whether session `i`, about to be polled, must wait to answer its first flight: it is a responder's session that
    /// has not answered yet and the budget has no room for its dialer's window, or answers it must not overtake wait. A
    /// session that may answer takes its reservation when its answer leaves (`first_sent`). Its flight is validated
    /// when it is not counted as half-open: it came behind an opened retry token or resumes.
    pub(crate) fn first_hold(&mut self, i: usize) -> bool {
        let cap = self.first_cap();
        let Some(s) = self.slots.get(i) else { return false };
        if cap == 0 || !s.m.in_use || s.m.client {
            return false;
        }
        match s.m.first_state {
            FIRST_WAIT => return true,
            FIRST_NONE => {}
            _ => return false,
        }
        if s.conn.as_ref().is_none_or(|c| c.is_connected() || c.is_closed()) {
            return false;
        }
        let val = !s.m.half_open;
        if self.first_free_for(cap, val) {
            return false;
        }
        self.first_queue(i, val);
        true
    }

    /// Session `i` just wrote a datagram: when it is the answer to a first flight, it takes its reservation now. A
    /// session whose first flight gets no answer (a forged one that fails its handshake) takes none.
    pub(crate) fn first_sent(&mut self, i: usize, now: u64) {
        if self.first_cap() == 0 {
            return;
        }
        let Some(s) = self.slots.get(i) else { return };
        if !s.m.in_use || s.m.client || s.m.first_state != FIRST_NONE {
            return;
        }
        if s.conn.as_ref().is_none_or(|c| c.is_connected() || c.is_closed()) {
            return;
        }
        let val = !s.m.half_open;
        self.first_reserve(i, val, now);
    }

    /// Session `i` takes an initial window of the budget: its answer leaves now.
    fn first_reserve(&mut self, i: usize, val: bool, now: u64) {
        // Two of the node's handshake round trips for the Finish to come, the floor before the node has one.
        let pre = self.rtt.lrtt().saturating_mul(2).clamp(FIRST_FLOOR, FIRST_LIFE);
        let Some(s) = self.slots.get_mut(i) else { return };
        s.m.first_state = FIRST_ANSWER;
        s.m.first_val = val;
        s.m.first_at = now;
        s.m.first_until = now.saturating_add(pre);
        s.m.first = INITIAL_CWND;
        self.first_used = self.first_used.saturating_add(INITIAL_CWND);
        if !val {
            self.first_unval = self.first_unval.saturating_add(INITIAL_CWND);
        }
    }

    /// `len` bytes of session `i`'s dialer arrived: they come off its reservation. Less than a smallest datagram left
    /// is given back with them: a window stops short of its last datagram that does not fit it.
    pub(crate) fn first_arrived(&mut self, i: usize, len: usize, now: u64) {
        let Some(s) = self.slots.get(i) else { return };
        if matches!(s.m.first_state, FIRST_ANSWER | FIRST_WINDOW) {
            let left = s.m.first.saturating_sub(len as u64);
            let left = if left < u64::from(MIN_MTU) { 0 } else { left };
            self.first_set(i, left, now);
        }
    }

    /// Bring session `i`'s reservation up to date after a call on it: at the Finish it lapses two handshake round trips
    /// later (the time from the answer to the Finish, at least [`FIRST_FLOOR`], at most [`FIRST_LIFE`]), and at its
    /// time, or once the session ended, it is given back. What the dialer has not sent by then it sends paced: a dialer
    /// whose answer waited took the wait into its round trip and spreads its window over it.
    pub(crate) fn first_note(&mut self, i: usize, now: u64) {
        let Some(s) = self.slots.get_mut(i) else { return };
        if !matches!(s.m.first_state, FIRST_ANSWER | FIRST_WINDOW) {
            return;
        }
        let (connected, ended) = s.conn.as_ref().map_or((false, true), |c| (c.is_connected(), c.is_closed()));
        if s.m.first_state == FIRST_ANSWER && connected {
            s.m.first_state = FIRST_WINDOW;
            let rtt = now.saturating_sub(s.m.first_at).saturating_mul(2).clamp(FIRST_FLOOR, FIRST_LIFE);
            s.m.first_until = now.saturating_add(rtt);
        }
        if ended || !s.m.in_use || now >= s.m.first_until {
            self.first_set(i, 0, now);
        }
    }

    /// The deadline session `i`'s reservation adds to its timer.
    pub(crate) fn first_deadline(&self, i: usize) -> Option<u64> {
        self.slots
            .get(i)
            .filter(|s| matches!(s.m.first_state, FIRST_ANSWER | FIRST_WINDOW))
            .map(|s| s.m.first_until)
    }

    /// Session `i` holds `bytes` of the budget now; at 0 its first window is done. When the room grew, the oldest
    /// answers waiting for it go.
    pub(crate) fn first_set(&mut self, i: usize, bytes: u64, now: u64) {
        let Some(s) = self.slots.get_mut(i) else { return };
        let old = core::mem::replace(&mut s.m.first, bytes);
        if bytes == 0 && matches!(s.m.first_state, FIRST_ANSWER | FIRST_WINDOW) {
            s.m.first_state = FIRST_DONE;
        }
        self.first_used = self.first_used.saturating_sub(old).saturating_add(bytes);
        if !s.m.first_val {
            self.first_unval = self.first_unval.saturating_sub(old).saturating_add(bytes);
        }
        if bytes < old {
            self.first_wake(now);
        }
    }

    /// Session `i` leaves the table: what it holds goes back, and an answer it waited for is no longer waited for.
    pub(crate) fn first_free(&mut self, i: usize, now: u64) {
        self.first_set(i, 0, now);
        if let Some(s) = self.slots.get_mut(i) {
            s.m.first_state = FIRST_NONE;
        }
    }

    /// Put session `i` at the end of the answers of its kind waiting for room. An entry it left when it was freed is
    /// reused: the lists hold a slot once.
    fn first_queue(&mut self, i: usize, val: bool) {
        let Ok(idx) = u32::try_from(i) else { return };
        let Some(s) = self.slots.get_mut(i) else { return };
        s.m.first_state = FIRST_WAIT;
        s.m.first_val = val;
        self.counters.first_held += 1;
        if s.m.first_wait {
            return;
        }
        s.m.first_wait = true;
        s.m.first_next = NIL;
        let l = usize::from(!val);
        let tail = self.first_tail.get(l).copied().unwrap_or(NIL);
        match self.slots.get_mut(tail as usize) {
            Some(t) => t.m.first_next = idx,
            None => {
                if let Some(h) = self.first_head.get_mut(l) {
                    *h = idx;
                }
            }
        }
        if let Some(t) = self.first_tail.get_mut(l) {
            *t = idx;
        }
    }

    /// Link session `i`, waiting already, at the end of the list of kind `val`.
    fn first_requeue(&mut self, i: usize, val: bool) {
        if let Some(s) = self.slots.get_mut(i) {
            s.m.first_state = FIRST_NONE;
        }
        self.counters.first_held = self.counters.first_held.saturating_sub(1);
        self.first_queue(i, val);
    }

    /// Answer the waiting first flights while the budget has room: the validated ones first, then the others, oldest
    /// first in each list. Each takes its reservation as it is woken, so a later first flight cannot take the room
    /// first.
    fn first_wake(&mut self, now: u64) {
        let cap = self.first_cap();
        for l in 0..2 {
            let val = l == 0;
            while let Some(h) = self.first_head.get(l).copied().filter(|h| *h != NIL) {
                if !self.first_fits(cap, val) {
                    return;
                }
                let (next, state) = match self.slots.get_mut(h as usize) {
                    Some(s) => {
                        let next = core::mem::replace(&mut s.m.first_next, NIL);
                        s.m.first_wait = false;
                        let live = s.m.in_use && s.m.first_state == FIRST_WAIT;
                        (next, live.then_some(s.m.first_val))
                    }
                    None => (NIL, None),
                };
                if let Some(head) = self.first_head.get_mut(l) {
                    *head = next;
                }
                if next == NIL
                    && let Some(tail) = self.first_tail.get_mut(l)
                {
                    *tail = NIL;
                }
                // An entry its slot left when it was freed, reused since by an answer of the other kind, moves there.
                if state == Some(!val) {
                    self.first_requeue(h as usize, !val);
                }
                let ready = state == Some(val);
                if ready {
                    self.first_reserve(h as usize, val, now);
                    self.mark_dirty(h as usize, now);
                }
            }
        }
    }
}
