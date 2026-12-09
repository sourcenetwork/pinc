---------------------------- MODULE FirstWindows ----------------------------
(***************************************************************************)
(* The budget of first windows of pinc-core first.rs (pinc#427): a         *)
(* responder answers a first flight only while the initial windows of the  *)
(* sessions it answered and has not heard out fit its budget, over every   *)
(* interleaving of first flights, Finishes, the dialers' window packets,   *)
(* the reads of the responder's socket, the lapse of a reservation and the *)
(* end of a session, at small sizes. A window is W units, the budget CAP   *)
(* units (at least W, as first_cap makes it); res[s] is what session s     *)
(* holds of the budget, unsent[s] the units of its window its dialer has   *)
(* not sent, inbuf[s] those in the socket.                                 *)
(*                                                                         *)
(* VAL are the sessions whose first flight is validated at the start      *)
(* (behind an opened retry token, or a resumption): they may use the     *)
(* whole budget and wait in a list of their own, served first; the others *)
(* share half of it (at least W). A session is a slot of the table: once  *)
(* it is gone the slot takes a new first flight of either kind (Reuse),  *)
(* at most REUSES times in all, so val[s] is the kind of the slot's       *)
(* current session. Answered holds for finitely many first flights: under *)
(* an endless stream of validated ones an unvalidated answer waits until  *)
(* its session's life ends (HALF_OPEN_LIFE), as validated ones go first.  *)
(*                                                                         *)
(* Checked:                                                                *)
(*                                                                         *)
(*  - the units reserved are the sum of the reservations and never pass    *)
(*    the budget (Budget), so the window units of the sessions that hold a *)
(*    reservation in the socket never pass it either (Covered, InBuffer);  *)
(*  - the unvalidated reservations never pass half the budget (Half), and  *)
(*    a validated answer waits only while one more window does not fit the *)
(*    whole budget (ValFirst), and no unvalidated one is answered ahead of *)
(*    it (ValAhead);                                                       *)
(*  - a first flight waits only behind a reservation or an older waiting   *)
(*    one: a dialer alone is answered at once (Alone);                     *)
(*  - an answer waits only while it does not fit or an answer it must not  *)
(*    overtake waits, and some session holds a reservation that will be    *)
(*    given back (NoStuck), and every waiting answer is given or its       *)
(*    session ended (Answered, with fairness on the dialers' sends and the *)
(*    socket's reads only);                                                *)
(*  - every entry of a list is a waiting session of the list's kind, also *)
(*    after its slot was freed and reused (ListKind);                      *)
(*  - FirstWindows_nobudget.cfg (BUG_NO_BUDGET: every answer at once)      *)
(*    breaks Budget, FirstWindows_nowake.cfg (BUG_NO_WAKE: a release wakes *)
(*    nobody) breaks NoStuck, FirstWindows_nosplit.cfg (BUG_NO_SPLIT: one  *)
(*    list and no half) breaks Half and ValAhead, FirstWindows_stale.cfg   *)
(*    (BUG_STALE: a session that ends leaves its entry, and the slot's     *)
(*    next session that waits keeps it, as first.rs did before pinc#473's *)
(*    review) breaks ListKind.                                             *)
(*                                                                         *)
(* Lean counterpart: proofs/lean/Pinc/FirstWindows.lean. The dialer's      *)
(* initial window (Cc.tla INITC) is unchanged.                             *)
(***************************************************************************)
EXTENDS Naturals, Sequences, FiniteSets
CONSTANTS SESS, VAL, W, CAP, REUSES, BUG_NO_BUDGET, BUG_NO_WAKE, BUG_NO_SPLIT, BUG_STALE
VARIABLES st, res, unsent, inbuf, qv, qu, used, val, reused
vars == <<st, res, unsent, inbuf, qv, qu, used, val, reused>>

States == {"idle", "wait", "answer", "window", "done", "gone"}
Held == {"answer", "window"}
\* first_cap: the budget is never below one window.
CAPE == IF CAP < W THEN W ELSE CAP
\* The unvalidated answers' share: half the budget, at least one window.
HALF == IF CAPE \div 2 < W THEN W ELSE CAPE \div 2
\* first_fits: with nothing reserved one more window always fits.
Fits(u) == BUG_NO_BUDGET \/ u = 0 \/ u + W <= CAPE
HalfOK(uu) == BUG_NO_SPLIT \/ uu = 0 \/ uu + W <= HALF
\* The list a session's answer waits in; without the split every answer is in one.
IsVal(s) == ~BUG_NO_SPLIT /\ val[s]

RECURSIVE SumOf(_, _)
SumOf(f, S) == IF S = {} THEN 0 ELSE LET s == CHOOSE s \in S : TRUE IN f[s] + SumOf(f, S \ {s})
\* The units the unvalidated answers hold, as the endpoint counts them (first_unval), and as they are.
UUk(r) == SumOf([s \in SESS |-> IF IsVal(s) THEN 0 ELSE r[s]], SESS)
UU(r) == SumOf([s \in SESS |-> IF val[s] THEN 0 ELSE r[s]], SESS)

\* first_wake: how many of the waiting answers go, oldest first, from u units reserved (uu of them unvalidated).
RECURSIVE AdmitV(_, _)
AdmitV(l, u) == IF l = <<>> \/ ~Fits(u) THEN 0 ELSE 1 + AdmitV(Tail(l), u + W)
RECURSIVE AdmitU(_, _, _)
AdmitU(l, u, uu) == IF l = <<>> \/ ~Fits(u) \/ ~HalfOK(uu) THEN 0 ELSE 1 + AdmitU(Tail(l), u + W, uu + W)

\* After a release that leaves st1, res1 and used1, with the lists lv and lu: the validated answers go first, then,
\* once none waits, the unvalidated ones, a window each.
Wake(st1, res1, used1, lv, lu) ==
    LET kv == IF BUG_NO_WAKE THEN 0 ELSE AdmitV(lv, used1)
        ku == IF BUG_NO_WAKE \/ kv < Len(lv) THEN 0 ELSE AdmitU(lu, used1 + kv * W, UUk(res1))
        woken == {lv[i] : i \in 1..kv} \cup {lu[i] : i \in 1..ku}
    IN /\ st' = [s \in SESS |-> IF s \in woken THEN "answer" ELSE st1[s]]
       /\ res' = [s \in SESS |-> IF s \in woken THEN W ELSE res1[s]]
       /\ used' = used1 + (kv + ku) * W
       /\ qv' = SubSeq(lv, kv + 1, Len(lv))
       /\ qu' = SubSeq(lu, ku + 1, Len(lu))

Init == /\ st = [s \in SESS |-> "idle"]
        /\ res = [s \in SESS |-> 0]
        /\ unsent = [s \in SESS |-> 0]
        /\ inbuf = [s \in SESS |-> 0]
        /\ qv = <<>>
        /\ qu = <<>>
        /\ used = 0
        /\ val = [s \in SESS |-> s \in VAL]
        /\ reused = 0

\* first_hold: an answer goes at once when it fits and no answer it must not overtake waits, else it waits at the end
\* of its list.
Free(s) == IF IsVal(s) THEN qv = <<>> /\ Fits(used) ELSE qv = <<>> /\ qu = <<>> /\ Fits(used) /\ HalfOK(UUk(res))
InQ(s) == (\E i \in 1..Len(qv) : qv[i] = s) \/ (\E i \in 1..Len(qu) : qu[i] = s)

\* A first flight arrives and is answered or waits. With BUG_STALE a slot still in a list stays where it is.
Arrive(s) == /\ st[s] = "idle"
             /\ IF Free(s)
                THEN /\ st' = [st EXCEPT ![s] = "answer"]
                     /\ res' = [res EXCEPT ![s] = W]
                     /\ used' = used + W
                     /\ UNCHANGED <<qv, qu>>
                ELSE /\ st' = [st EXCEPT ![s] = "wait"]
                     /\ IF BUG_STALE /\ InQ(s) THEN UNCHANGED <<qv, qu>>
                        ELSE IF IsVal(s) THEN qv' = Append(qv, s) /\ UNCHANGED qu
                        ELSE qu' = Append(qu, s) /\ UNCHANGED qv
                     /\ UNCHANGED <<res, used>>
             /\ UNCHANGED <<unsent, inbuf, val, reused>>

\* The dialer's Finish is read: its window may follow.
Finish(s) == /\ st[s] = "answer"
             /\ st' = [st EXCEPT ![s] = "window"]
             /\ unsent' = [unsent EXCEPT ![s] = W]
             /\ UNCHANGED <<res, inbuf, qv, qu, used, val, reused>>

\* The dialer sends a unit of its window into the responder's socket (paced or not: any interleaving).
Send(s) == /\ unsent[s] > 0
           /\ unsent' = [unsent EXCEPT ![s] = @ - 1]
           /\ inbuf' = [inbuf EXCEPT ![s] = @ + 1]
           /\ UNCHANGED <<st, res, qv, qu, used, val, reused>>

\* first_arrived: the host reads a unit of s's window; it comes off s's reservation, and the room it frees wakes.
Read(s) == /\ inbuf[s] > 0
           /\ inbuf' = [inbuf EXCEPT ![s] = @ - 1]
           /\ UNCHANGED <<unsent, val, reused>>
           /\ IF st[s] \in Held /\ res[s] > 0
              THEN LET r == res[s] - 1
                   IN Wake([st EXCEPT ![s] = IF r = 0 THEN "done" ELSE @], [res EXCEPT ![s] = r], used - 1, qv, qu)
              ELSE UNCHANGED <<st, res, qv, qu, used>>

\* first_note at the reservation's time: what is left is given back; the dialer may still send the rest of its window.
Lapse(s) == /\ st[s] \in Held
            /\ Wake([st EXCEPT ![s] = "done"], [res EXCEPT ![s] = 0], used - res[s], qv, qu)
            /\ UNCHANGED <<unsent, inbuf, val, reused>>

\* first_free: the session ends at any point; what it holds goes back and its waiting answer leaves its list
\* (first_unlink). With BUG_STALE the entry stays.
End(s) == /\ st[s] \in {"wait", "answer", "window"}
          /\ LET drop(q) == IF BUG_STALE THEN q ELSE SelectSeq(q, LAMBDA x : x # s)
             IN Wake([st EXCEPT ![s] = "gone"], [res EXCEPT ![s] = 0], used - res[s], drop(qv), drop(qu))
          /\ unsent' = [unsent EXCEPT ![s] = 0]
          /\ UNCHANGED <<inbuf, val, reused>>

\* The slot of a session that is gone takes a new first flight's session, of either kind, once the socket holds
\* nothing of the old one's window.
Reuse(s) == /\ st[s] = "gone"
            /\ inbuf[s] = 0
            /\ reused < REUSES
            /\ reused' = reused + 1
            /\ st' = [st EXCEPT ![s] = "idle"]
            /\ val' \in {[val EXCEPT ![s] = k] : k \in BOOLEAN}
            /\ UNCHANGED <<res, unsent, inbuf, qv, qu, used>>

Next == \E s \in SESS : Arrive(s) \/ Finish(s) \/ Send(s) \/ Read(s) \/ Lapse(s) \/ End(s) \/ Reuse(s)

Spec == Init /\ [][Next]_vars /\ \A s \in SESS : WF_vars(Finish(s)) /\ WF_vars(Send(s)) /\ WF_vars(Read(s))

TypeOK == /\ st \in [SESS -> States]
          /\ res \in [SESS -> 0..W]
          /\ unsent \in [SESS -> 0..W]
          /\ inbuf \in [SESS -> 0..W]
          /\ used \in Nat
          /\ reused \in 0..REUSES

Budget == used = SumOf(res, SESS) /\ used <= CAPE
Half == UU(res) <= HALF
Covered == \A s \in SESS : /\ st[s] = "window" => res[s] = unsent[s] + inbuf[s]
                           /\ st[s] = "answer" => res[s] = W /\ unsent[s] = 0 /\ inbuf[s] = 0
                           /\ st[s] \notin Held => res[s] = 0
InBuffer == SumOf([s \in SESS |-> IF st[s] \in Held THEN inbuf[s] ELSE 0], SESS) <= CAPE
Waiting == /\ \A s \in SESS : st[s] = "wait" <=> InQ(s)
           /\ \A i, j \in 1..Len(qv) : i # j => qv[i] # qv[j]
           /\ \A i, j \in 1..Len(qu) : i # j => qu[i] # qu[j]
           /\ \A i \in 1..Len(qv) : IsVal(qv[i])
           /\ \A i \in 1..Len(qu) : ~IsVal(qu[i])
\* An entry of a list whose session waits is of the list's kind: a slot reused by another kind is never left in the
\* list of its old one.
ListKind == /\ \A i \in 1..Len(qv) : st[qv[i]] = "wait" => IsVal(qv[i])
            /\ \A i \in 1..Len(qu) : st[qu[i]] = "wait" => ~IsVal(qu[i])
ValFirst == \A s \in SESS : val[s] /\ st[s] = "wait" => used > 0 /\ ~Fits(used)
\* No unvalidated answer goes while a validated one waits and keeps waiting: none is answered ahead of it.
ValAhead == [][\A s, t \in SESS : val[s] /\ ~val[t] =>
                 ~(st[s] = "wait" /\ st'[s] = "wait" /\ st[t] # "answer" /\ st'[t] = "answer")]_vars
NoStuck == /\ qv # <<>> => used > 0 /\ ~Fits(used)
           /\ qu # <<>> => qv # <<>> \/ (used > 0 /\ ~Fits(used)) \/ (UUk(res) > 0 /\ ~HalfOK(UUk(res)))
Alone == [][\A s \in SESS : st[s] = "idle" /\ st'[s] = "wait" => used > 0 \/ qv # <<>> \/ qu # <<>>]_vars
Answered == \A s \in SESS : st[s] = "wait" ~> st[s] \in {"answer", "window", "done", "gone"}
=============================================================================
