---------------------------- MODULE HalfOpenOps -----------------------------
(***************************************************************************)
(* The half-open bookkeeping of the pinc-core endpoint, step for step: the *)
(* admission of a first flight (rx.rs unrouted, accept; offer for an id    *)
(* that sessions hold), the end of the unauthenticated phase (events.rs    *)
(* on_established), the release of a slot (endpoint.rs free_slot), the     *)
(* deadline a session holds (timers.rs settle) and the timer loop          *)
(* (timers.rs handle_timeout, run_timer). HalfOpen.tla checks them over    *)
(* every interleaving at small sizes; TraceHalfOpen.tla replays the        *)
(* recorded calls of the real endpoint.                                    *)
(*                                                                         *)
(* The state e: slots (a function from the slot numbers, each Free or a    *)
(* session [created, unauth, counted, tok, life, dl]: when it was made,    *)
(* whether its peer is still unauthenticated, whether it counts against    *)
(* the cap, whether it counts against the token bound instead (admitted    *)
(* behind a retry token, rx.rs MAX_TOKEN_HALF_OPEN), how long it lives     *)
(* while unauthenticated (the base life, or the hold once it answered as a *)
(* responder: rx.rs HALF_OPEN_LIFE, HALF_OPEN_HOLD, slot.rs                *)
(* half_open_life), and the deadline it holds in the heap, NoDl for none)  *)
(* and count, the endpoint's counter of counted sessions. A                *)
(* message type is its first byte: 1 a full Initial, 2 a short Initial, 6  *)
(* a resumption Hello.                                                     *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets

NoDl == -1
Free == [use |-> FALSE, created |-> 0, unauth |-> FALSE, counted |-> FALSE, tok |-> FALSE, life |-> 0, dl |-> NoDl]
Table0(k) == [j \in 0..(k - 1) |-> Free]
Min2(a, b) == IF a <= b THEN a ELSE b
MinOf(S) == CHOOSE x \in S : \A y \in S : x <= y

\* unrouted: the size floor of each first message type (a Hello's is a full Initial's: both
\* carry an ML-KEM-768 encapsulation key); any other type starts nothing
First(kind) == kind \in {1, 2, 6}
Floor(kind, full, short, hello) == CASE kind = 1 -> full [] kind = 2 -> short [] kind = 6 -> hello [] OTHER -> 0
\* a forgery of this type is one the responder would only reject, or not answer at all (a short Initial of a prekey
\* this node does not hold, a Hello whole in its first packet whose ticket does not open or that does not parse): the
\* endpoint answers it without a session, and it takes no half-open slot. A Hello whose first packet holds a part of it
\* cannot be told from a genuine one yet: it goes to the cap as a full Initial does
Forged(kind) == kind \in {2, 6}
\* admitted: the datagram meets the floor, and fewer than max sessions are counted unless the flight is exempt
\* (resume: the Hello is whole in its first packet, names a registered protocol and an unused ticket that opens; or a
\* retry token that opens for the flight's address and id comes in front of it, retry.rs)
Admit(count, kind, len, resume, max, full, short, hello) ==
    len >= Floor(kind, full, short, hello) /\ (resume \/ count < max)
\* half of r, rounded up (without the sum r + 1, which a room of 2^31 - 1 would overflow)
Half(r) == (r \div 2) + (r % 2)
\* offer: a first flight for an id that held sessions hold, each of which refused it as a first flight other than its
\* own, goes to the admission above only while the id has fewer than maxh holders (MAX_CANDIDATES); else it is dropped
\* and counted (holders_refused). Nothing an arrival does frees a session: the flight gets a session beside the holders.
Room(held, maxh) == held < maxh
\* a first flight the cap refused although it met its floor and its id had room for it: the retry ring takes a retry
\* while it has room (rq entries); nothing else is kept. A flight the holder limit refused gets none (offer drops it).
Offer(ring, rq) == IF ring < rq THEN ring + 1 ELSE ring

\* accept: the slot becomes an unauthenticated session made now, counted unless it is exempt (a ticket or a token),
\* under the token bound when tok (admitted behind a token), living the base life
Make(e, j, now, resume, tok, life) ==
    [slots |-> [e.slots EXCEPT ![j] = [use |-> TRUE, created |-> now, unauth |-> TRUE,
                                       counted |-> ~resume, tok |-> tok, life |-> life, dl |-> NoDl]],
     count |-> IF resume THEN e.count ELSE e.count + 1]
\* a dial of this node (commands.rs connect): a session that is neither unauthenticated nor counted
Dial(e, j, now, life) ==
    [e EXCEPT !.slots[j] = [use |-> TRUE, created |-> now, unauth |-> FALSE, counted |-> FALSE, tok |-> FALSE,
                            life |-> life, dl |-> NoDl]]
\* the session answered as a responder (its flight went out): it lives the hold from now on (slot.rs half_open_life)
Answer(e, j, hold) == [e EXCEPT !.slots[j].life = hold]
\* on_established: the peer is authenticated; a counted session leaves the count, one behind a token its bound
Establish(e, j) ==
    [slots |-> [e.slots EXCEPT ![j].unauth = FALSE, ![j].counted = FALSE, ![j].tok = FALSE],
     count |-> IF e.slots[j].counted THEN e.count - 1 ELSE e.count]
\* free_slot: the slot is free again; a counted session leaves the count (saturating in the code, never below 0 here)
Release(e, j) ==
    [slots |-> [e.slots EXCEPT ![j] = Free],
     count |-> IF e.slots[j].counted THEN e.count - 1 ELSE e.count]

\* the end of an unauthenticated session's life (its own: the base or the hold): the first instant at which it has run
\* out, one past created + life, and run_timer's test for it
End(s) == s.created + s.life + 1
Expired(s, now) == s.use /\ s.unauth /\ now >= End(s)
\* settle: the session's deadline is the earliest of its own d and, while it is unauthenticated, the end of its life
Settle(e, j, d) ==
    [e EXCEPT !.slots[j].dl = IF e.slots[j].unauth THEN Min2(d, End(e.slots[j])) ELSE d]
\* poll_timeout: the earliest deadline in the heap, none while the event queue is stalled
Dls(sl) == {sl[j].dl : j \in {x \in DOMAIN sl : sl[x].dl # NoDl}}
Poll(sl, stalled) == IF stalled \/ Dls(sl) = {} THEN NoDl ELSE MinOf(Dls(sl))
CountOf(sl) == Cardinality({j \in DOMAIN sl : sl[j].counted})
\* the sessions behind a token, the endpoint's token_half_open
TCountOf(sl) == Cardinality({j \in DOMAIN sl : sl[j].tok})

\* handle_timeout: pop the earliest due deadline (the lower slot on a tie), at most k times, stopping when the event
\* queue stalls (after cut pops); run_timer frees an expired session (expiry at now >= End + shift; shift -1: one tick
\* sooner, at the limit itself, the rule the endpoint had before it asked the transport's; 1: one tick late),
\* else the connection's own timer runs: d is its next deadline, Gone when the connection ended (settle frees it); a
\* deadline not after now is moved to now + 1
Gone == -2
Due(sl, now) == {j \in DOMAIN sl : sl[j].dl # NoDl /\ sl[j].dl <= now}
Pop(sl, now) == CHOOSE j \in Due(sl, now) :
                    \A x \in Due(sl, now) : sl[j].dl < sl[x].dl \/ (sl[j].dl = sl[x].dl /\ j <= x)
ExpiredAt(s, now, shift) == s.use /\ s.unauth /\ now >= End(s) + shift
RunTimer(e, j, now, d, shift) ==
    IF ExpiredAt(e.slots[j], now, shift) \/ d = Gone THEN Release(e, j)
    ELSE LET e1 == Settle(e, j, d)
         IN IF e1.slots[j].dl <= now THEN [e1 EXCEPT !.slots[j].dl = now + 1] ELSE e1
RECURSIVE Loop(_, _, _, _, _, _)
Loop(e, now, ds, shift, fuel, cut) ==
    IF fuel = 0 \/ cut = 0 \/ Due(e.slots, now) = {} THEN e
    ELSE LET j == Pop(e.slots, now)
         IN Loop(RunTimer([e EXCEPT !.slots[j].dl = NoDl], j, now, ds[j], shift),
                 now, ds, shift, fuel - 1, cut - 1)
=============================================================================
