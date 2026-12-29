---------------------------- MODULE RekeyParts ----------------------------
(***************************************************************************)
(* The halves of the key roll's messages: what pinc-transport              *)
(* conn/keys/bodies.rs does with the ones that arrive (Bodies::take).      *)
(*                                                                         *)
(* The story. A request or an answer of a key roll is too long for the     *)
(* smallest packet, so its public body is cut in two and each half travels *)
(* in a packet of its own, with the name of the message it belongs to. The *)
(* network loses, repeats and reorders the packets, and a sender that gave *)
(* a message up sends another one. The receiver has room for one body. It  *)
(* must act only on a body that is whole and that is one message: two      *)
(* halves of two different messages put together would be a body nobody    *)
(* sent.                                                                   *)
(*                                                                         *)
(* A half is <<m, h>>: message m, half h (1 or 2). What the receiver has   *)
(* is `parts`: NONE, or the message the halves belong to (of) and which of *)
(* its two halves came (have). `body` is what the two places of the buffer *)
(* hold, and by whom each was written; the code cannot see that, so it is  *)
(* used by the statements only.                                            *)
(*                                                                         *)
(* Checked (RekeyParts.cfg):                                               *)
(*   NoMix       a message acted on is made of its own two halves;         *)
(*   TwoHalves   each time the receiver acts, two halves had arrived since *)
(*               the time before: a repeat of one half is not a message;   *)
(*   HaveIsHeld  a half the receiver counts as there is there.             *)
(* Two configs break a guard of the code and must fail:                    *)
(*   RekeyParts_nomatch   MATCH = FALSE: a half is counted without looking *)
(*               at the name on it. Half 1 of message 1 and half 2 of      *)
(*               message 2 then make a body nobody sent: NoMix fails.      *)
(*   RekeyParts_noforget  FORGET = FALSE: the receiver does not forget the *)
(*               halves once it acted. One repeated half then makes it act *)
(*               again: TwoHalves fails.                                   *)
(* TraceKeyLayer.tla replays the real connections with Take. Lean          *)
(* counterpart: Pinc/RekeyParts.lean.                                      *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Msgs,      \* the messages a peer may send, in any order and number
          MaxGot,    \* how many arrivals a behaviour has at most
          MATCH, FORGET      \* the two guards of the code; the red configs switch one off

NONE == [none |-> TRUE]      \* nothing there

\* Bodies::take: half h of message m arrives. A half of another message begins anew. When both halves are there the
\* message is whole and the next half begins anew.
TakeWith(parts, m, h, match, forget) ==
    LET \* the halves already there that this one may join
        old == IF parts # NONE /\ (parts.of = m \/ ~match) THEN parts.have ELSE {}
        \* with this one
        have == old \cup {h}
        \* both are there
        whole == have = {1, 2}
    IN [parts |-> IF whole /\ forget THEN NONE ELSE [of |-> m, have |-> have], whole |-> whole]

\* the code as it is, for the trace validation
Take(parts, m, h) == TakeWith(parts, m, h, TRUE, TRUE)

VARIABLES parts,     \* what the receiver knows of the message that arrives
          body,      \* body[h]: the message whose half was written last in place h (0: none)
          acted,     \* the last time it acted: the message it took and the two halves it was made of, or NONE
          fresh,     \* how many halves arrived since it acted (or began)
          got        \* how many halves arrived in all
vars == <<parts, body, acted, fresh, got>>

Init == parts = NONE /\ body = [h \in 1..2 |-> 0] /\ acted = NONE /\ fresh = 0 /\ got = 0

\* half h of message m arrives: any half of any message, as often as the network likes
Arrive(m, h) ==
    LET k == TakeWith(parts, m, h, MATCH, FORGET)
        b == [body EXCEPT ![h] = m]
    IN /\ got < MaxGot
       /\ got' = got + 1
       /\ parts' = k.parts
       /\ body' = b
       \* the receiver acts on the body it has; the message is the one named by the half that came last
       /\ acted' = IF k.whole THEN [of |-> m, from |-> b, after |-> fresh + 1] ELSE acted
       /\ fresh' = IF k.whole THEN 0 ELSE fresh + 1

Next == \E m \in Msgs, h \in 1..2 : Arrive(m, h)
Spec == Init /\ [][Next]_vars

\* a message acted on is made of its own two halves
NoMix == acted # NONE => \A h \in 1..2 : acted.from[h] = acted.of
\* the receiver never acts on one half and what was left of a message it already took
TwoHalves == acted # NONE => acted.after >= 2
\* a half counted as there is in its place
HaveIsHeld == parts # NONE => \A h \in parts.have : body[h] = parts.of
=============================================================================
