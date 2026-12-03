--------------------------- MODULE FacadeAdmitHold ---------------------------
(***************************************************************************)
(* A hub's access hook holding a member's hub session (Admission::hold,    *)
(* Builder::admission_hold), and the refusal a member hears of.            *)
(*                                                                         *)
(* Who acts. Members open hub sessions (two per member, so one can be held *)
(* while another is not); the hub decides each on the hook's answer for   *)
(* its peer: admit, hold or deny. An admitted session is taken up: the     *)
(* hub's node attaches it (membership, topics) and the relay role adopts   *)
(* it. A held session stays up and is taken up by neither until the host  *)
(* calls admission_changed after the hook's answer changed: the session    *)
(* then goes on if the hook admits the peer, waits if it still holds it,   *)
(* and closes as a refusal otherwise. A hold runs out Bound ticks after    *)
(* the session came up, and the session then closes as a refusal. A       *)
(* refusal (close code 3) puts the member in its deny backoff and tells it *)
(* which hub refused it. Any session may also end for another reason (the  *)
(* member's own watchdog, a lost path), which is no refusal. The host      *)
(* edits its hook at any time and calls admission_changed with each edit.  *)
(*                                                                         *)
(* What must never happen. Anything of a session reaching the hub's node   *)
(* or the relay role while the hook does not admit its peer (NoLeak). A    *)
(* held session older than its bound (HoldBounded): the timer closes it at *)
(* its bound. A held session whose peer the hook no longer holds           *)
(* (HeldFresh): admission_changed decides it within the call. A refusal of *)
(* a member while the hook holds it and its hold has not run out           *)
(* (NoHeldRefusal): a held member never waits out the deny backoff. A      *)
(* refusal the member is not told of (Told).                               *)
(*                                                                         *)
(* Rust: crates/pinc/src/engine.rs `Core::{session_up, held_up,            *)
(* release_hub, recheck_held, expire_held, may_hold, tap}` and the         *)
(* `AcpCheck` arm of `on_event`; crates/pinc/src/engine/gate.rs            *)
(* `Admit::hold`, `Gate::hold`; crates/pinc/src/endpoint.rs                *)
(* `Endpoint::admission_changed`, `Builder::admission_hold`;               *)
(* crates/pinc-node/src/events.rs `Node::{hub_incoming, held_event,        *)
(* release_held, is_held, hold_members}`, `hub_closed` (the deny backoff   *)
(* and `NodeEvent::HubRefused`); crates/pinc/src/engine/topics.rs          *)
(* (`Event::HubRefused`).                                                  *)
(*                                                                         *)
(* Witnesses (scripts/proofs/tlc-facade.sh): Gated = FALSE is a hub whose *)
(* node attaches a held session as it comes up (no Node::hold_members):    *)
(* NoLeak fails. Tapped = FALSE hands the relay role a held session's      *)
(* Incoming, as the tap did before: NoLeak fails. Expire = FALSE never     *)
(* closes a held session: HoldBounded fails. Recheck = FALSE leaves held   *)
(* sessions to the timer at admission_changed: HeldFresh fails. HoldIsDeny *)
(* = TRUE is the code before the hold: a member the hook would hold is     *)
(* refused, NoHeldRefusal fails. Tell = FALSE is the code before the event:*)
(* Told fails.                                                             *)
(*                                                                         *)
(* Not modelled: the endpoint's per-peer answer and the 30 s cache, which  *)
(* FacadeAcpForget.tla covers (a held peer is let through there as one the *)
(* gate allows something); the bytes a held member writes, which stay     *)
(* unread until its first write after the release (checked by the tests). *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS
    Peers,       \* the members
    Bound,       \* the ticks a hold may last
    MaxT,        \* the last tick of the model
    Gated,       \* TRUE: the node holds a member session it accepts (FALSE: a witness config)
    Tapped,      \* TRUE: the relay role hears no held session (FALSE: a witness config)
    Expire,      \* TRUE: a hold that runs out closes the session (FALSE: a witness config)
    Recheck,     \* TRUE: admission_changed decides the held sessions (FALSE: a witness config)
    HoldIsDeny,  \* FALSE: a hold is not a refusal (TRUE: the code before, a witness config)
    Tell         \* TRUE: a refusal raises HubRefused (FALSE: a witness config)

Answers == {"admit", "hold", "deny"}
\* Each member opens up to two hub sessions.
Sess == Peers \X {1, 2}

VARIABLES
    hook,     \* the hook's answer per peer; the host edits it
    st,       \* per session: "none", "held", "up" (taken up) or "gone"
    until,    \* per session: the tick its hold runs out
    clock,    \* the hub's clock, in ticks
    node,     \* the sessions the hub's node attached
    relay,    \* the sessions the relay role adopted
    leak,     \* a session reached the node or the relay while the hook did not admit its peer
    backoff,  \* the members in their deny backoff
    told,     \* the members told of a refusal since it began
    cause     \* per peer: what the last refusal was for: "none", "deny", "expired" or "held" (a hold refused)

vars == <<hook, st, until, clock, node, relay, leak, backoff, told, cause>>

TypeOK ==
    /\ hook \in [Peers -> Answers]
    /\ st \in [Sess -> {"none", "held", "up", "gone"}]
    /\ until \in [Sess -> 0..(MaxT + Bound)]
    /\ clock \in 0..MaxT
    /\ node \subseteq Sess /\ relay \subseteq Sess
    /\ leak \in BOOLEAN
    /\ backoff \subseteq Peers /\ told \subseteq Peers
    /\ cause \in [Peers -> {"none", "deny", "expired", "held"}]

Init ==
    /\ hook \in [Peers -> Answers]
    /\ st = [s \in Sess |-> "none"]
    /\ until = [s \in Sess |-> 0]
    /\ clock = 0
    /\ node = {} /\ relay = {}
    /\ leak = FALSE
    /\ backoff = {} /\ told = {}
    /\ cause = [p \in Peers |-> "none"]

\* The session `s` of `p` is taken up: the node attaches it and the relay role adopts it.
TakeUp(S) ==
    /\ node' = node \cup S
    /\ relay' = relay \cup S

\* The sessions `S` close as a refusal (close code 3) for the reason `why`: their members enter the deny backoff and,
\* with the event, are told which hub refused them.
Refuse(S, why) ==
    LET ps == {s[1] : s \in S}
    IN /\ backoff' = backoff \cup ps
       /\ told' = IF Tell THEN told \cup ps ELSE told
       /\ cause' = [p \in Peers |-> IF p \in ps THEN why ELSE cause[p]]

\* A member's session `s` comes up and is decided on the hook's answer for its peer. A held session waits; without the
\* node's hold the node attaches it at once, and without the tap's guard the relay role adopts it at once.
Open(s) ==
    LET p == s[1]
        a == hook[p]
    IN /\ st[s] = "none"
       /\ IF a = "admit" THEN
            /\ st' = [st EXCEPT ![s] = "up"] /\ TakeUp({s})
            /\ UNCHANGED <<until, leak, backoff, told, cause>>
          ELSE IF a = "hold" /\ ~HoldIsDeny THEN
            /\ st' = [st EXCEPT ![s] = "held"]
            /\ until' = [until EXCEPT ![s] = clock + Bound]
            /\ node' = IF Gated THEN node ELSE node \cup {s}
            /\ relay' = IF Tapped THEN relay ELSE relay \cup {s}
            /\ leak' = (leak \/ ~Gated \/ ~Tapped)
            /\ UNCHANGED <<backoff, told, cause>>
          ELSE
            /\ st' = [st EXCEPT ![s] = "gone"]
            /\ Refuse({s}, IF a = "hold" THEN "held" ELSE "deny")
            /\ UNCHANGED <<until, node, relay, leak>>
       /\ UNCHANGED <<hook, clock>>

\* The hold of `s` ran out: with the timer the session closes as a refusal.
Lapse(s) ==
    /\ Expire
    /\ st[s] = "held" /\ until[s] <= clock
    /\ st' = [st EXCEPT ![s] = "gone"]
    /\ Refuse({s}, "expired")
    /\ UNCHANGED <<hook, until, clock, node, relay, leak>>

\* Time passes. A timer fires at its instant: with expiry no tick passes a held session's bound.
Tick ==
    /\ clock < MaxT
    /\ Expire => \A s \in Sess : st[s] = "held" => clock < until[s]
    /\ clock' = clock + 1
    /\ UNCHANGED <<hook, st, until, node, relay, leak, backoff, told, cause>>

\* A session ends for another reason (the member's watchdog, a lost path): no refusal.
End(s) ==
    /\ st[s] \in {"held", "up"}
    /\ st' = [st EXCEPT ![s] = "gone"]
    /\ node' = node \ {s} /\ relay' = relay \ {s}
    /\ UNCHANGED <<hook, until, clock, leak, backoff, told, cause>>

\* The member `p` dials again after its backoff, or after a session that was no refusal: its sessions are new.
Redial(p) ==
    /\ \A i \in {1, 2} : st[<<p, i>>] = "gone"
    /\ st' = [s \in Sess |-> IF s[1] = p THEN "none" ELSE st[s]]
    /\ backoff' = backoff \ {p}
    /\ told' = told \ {p}
    /\ UNCHANGED <<hook, until, clock, node, relay, leak, cause>>

\* The host edits its hook's answer for `p` and calls admission_changed for `p`: each held session of `p` goes on,
\* waits or closes as a refusal on the new answer. A session already taken up that the hook now refuses is the
\* access gate's to close (FacadeAcpForget.tla); here it stays.
Rehook(p, a) ==
    LET mine == {s \in Sess : s[1] = p /\ st[s] = "held"}
    IN /\ hook' = [hook EXCEPT ![p] = a]
       /\ IF Recheck /\ a = "admit" THEN
            /\ st' = [s \in Sess |-> IF s \in mine THEN "up" ELSE st[s]] /\ TakeUp(mine)
            /\ UNCHANGED <<backoff, told, cause>>
          ELSE IF Recheck /\ a = "deny" /\ mine # {} THEN
            /\ st' = [s \in Sess |-> IF s \in mine THEN "gone" ELSE st[s]]
            /\ Refuse(mine, "deny")
            /\ UNCHANGED <<node, relay>>
          ELSE UNCHANGED <<st, node, relay, backoff, told, cause>>
       /\ UNCHANGED <<until, clock, leak>>

Next ==
    \/ \E s \in Sess : Open(s) \/ Lapse(s) \/ End(s)
    \/ \E p \in Peers : Redial(p)
    \/ \E p \in Peers, a \in Answers : Rehook(p, a)
    \/ Tick

Spec == Init /\ [][Next]_vars

\* Nothing of a session reaches the hub's node or the relay role unless the hook admitted its peer when it was taken up.
NoLeak == ~leak /\ \A s \in node \cup relay : st[s] = "up" \/ st[s] = "gone"
\* No session is held past its bound.
HoldBounded == \A s \in Sess : st[s] = "held" => clock <= until[s]
\* Every held session's peer is one the hook holds.
HeldFresh == \A s \in Sess : st[s] = "held" => hook[s[1]] = "hold"
\* A member is refused only for a deny answer or a hold that ran out, never while the hook would hold it.
NoHeldRefusal == \A p \in Peers : cause[p] # "held"
\* Every member in its deny backoff was told which hub refused it.
Told == backoff \subseteq told
=============================================================================
