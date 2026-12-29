------------------------------- MODULE Settle --------------------------------
(***************************************************************************)
(* The keepalive plan as the endpoint applies it: pinc-core timers.rs      *)
(* settle_core, for one connected session that is not closing.             *)
(*                                                                         *)
(* After every input that touches a session the endpoint settles it; a     *)
(* connected session gets the plan of keepalive.rs (Inputs::plan, the      *)
(* operator Plan of KeepaliveOps.tla on u64 nanosecond words), stores it   *)
(* when it differs from the one it holds, and at every settle (fix C4),    *)
(* before the connection's own deadline is read, hands the connection the  *)
(* interval ping_at - last_tx (saturating), or none while                  *)
(* the keepalive is handed to the layer above (SetPulse). The connection   *)
(* sends a PING once that long passed without sending anything             *)
(* (Connection::set_keepalive; its timer is last_sent + interval).         *)
(*                                                                         *)
(* Every call that moves an input settles at once, at the same time, as    *)
(* the code does: a datagram sent (poll_transmit: note_sent sets last_tx,  *)
(* then settle_core; the active path's last packet moves only if it left   *)
(* on that path), one received (deliver sets last_rx and the path's last   *)
(* packet, then settle), an acknowledgement that empties the flight, application data (Write sets   *)
(* last_app), a timer, and SetPulse (which also clears the stored ping, so *)
(* the next settle applies again). The role, the side and whether the      *)
(* active path is direct are fixed per behaviour; the end of the quiet     *)
(* period after a resume is the constant QU. Times are whole seconds.      *)
(*                                                                         *)
(* A dial probing the session (QUIET_PROBE, sub.rs) marks it until the     *)
(* probe's packet goes (probed: probed_until > now and probed_ping_for not *)
(* yet at it). While it is marked, settle_core overrides the plan's ping:  *)
(* none outside a pulse (run_timer challenges the path and the             *)
(* connection's keepalive stands down), now in a pulse (the carrier sends  *)
(* it), and the overridden plan is the one stored. The mark ends when the  *)
(* probe's packet goes (ProbeSent: run_timer's challenge, a send, or the   *)
(* carrier's Pulse), when a packet of the peer comes back (Recv and Acked: *)
(* the ride clears it first), or when the probe ends otherwise (ProbeEnd:  *)
(* a lapse, a close of the dial).                                          *)
(*                                                                         *)
(* Properties (the documentation of settle_core, set_keepalive and         *)
(* SetPulse):                                                              *)
(*  - Applied: outside a pulse and a probe, the interval the connection    *)
(*    holds, counted from the last send, ends at the plan's ping (and      *)
(*    there is none when the plan has no ping): the plan is the one        *)
(*    applied;                                                             *)
(*  - PulseOff: while the keepalive is handed to the layer above the       *)
(*    connection holds no interval (the endpoint sends no PING itself);    *)
(*  - ProbeQuiet: while a probe of a session outside a pulse waits for its *)
(*    packet the connection holds no interval (the probe's challenge is    *)
(*    the packet);                                                         *)
(*  - ProbeDue: while a probe of a pulse session waits for its packet the  *)
(*    plan's ping is now, so the carrier is told it is due.                *)
(* Configs: Settle.cfg, every role, side and path kind but a quiet dialing *)
(* session on a direct path, no quiet period; Settle_watch.cfg (a quiet    *)
(* dialing session on a direct path) and Settle_held.cfg (a quiet period)  *)
(* check Applied where the plan's ping stays the same while the last send  *)
(* moves: with the fix of core.md (settle hands the interval over every    *)
(* time) the connection's PING falls at the plan. Before it the stored     *)
(* interval was not applied again and TLC found Applied violated there     *)
(* (the findings). Settle_w_probe.cfg is a witness: NoProbeOverride is     *)
(* violated, so a probe that stands a planned keepalive down is reached.   *)
(* Not modelled: the session's deadline, which includes now while the      *)
(* probe's packet waits.                                                   *)
(***************************************************************************)
EXTENDS Integers, FiniteSets
CONSTANTS TIMES, ROLES, DIALERS, DIRECTS, WATCH, QU
VARIABLES kind, now, tx, pa, app, flight, pulse, probed, plan, applied
vars == <<kind, now, tx, pa, app, flight, pulse, probed, plan, applied>>

INSTANCE KeepaliveOps

Kinds == {r \in [role : ROLES, dialer : DIALERS, direct : DIRECTS] : (Quiet(r) /\ r.dialer /\ r.direct) = WATCH}

In(t, tx1, pa1, app1, fl1) ==
    [role |-> kind.role, dialer |-> kind.dialer, direct |-> kind.direct, now |-> Sc(t), tx |-> Sc(tx1),
     pl |-> Sc(pa1), app |-> Sc(app1), qu |-> Sc(QU), flight |-> fl1]

\* the interval settle_core hands the connection for plan p
Interval(p, tx1, pl1) == IF pl1 \/ ~p.ping.some THEN None ELSE Some(N!SatSub(p.ping.v, Sc(tx1)))

\* the plan as settle_core overrides it while a probe of the session waits for its packet (QUIET_PROBE)
Probed(p, t, pl1, pr1) == IF ~pr1 THEN p ELSE [p EXCEPT !.ping = IF pl1 THEN Some(Sc(t)) ELSE None]

\* settle at t with these inputs, the plan held being plan0
Settled(t, tx1, pa1, app1, fl1, pl1, pr1, plan0) ==
    LET p == Probed(Plan(In(t, tx1, pa1, app1, fl1)), t, pl1, pr1)
    IN /\ now' = t /\ tx' = tx1 /\ pa' = pa1 /\ app' = app1 /\ flight' = fl1 /\ pulse' = pl1 /\ probed' = pr1
       /\ plan' = p
       /\ applied' = Interval(p, tx1, pl1)  \* fix C4: handed over every settle, whether the plan changed or not
       /\ UNCHANGED kind

Init == /\ kind \in Kinds
        /\ now = 0 /\ tx = 0 /\ pa = 0 /\ app = 0 /\ flight = FALSE /\ pulse = FALSE /\ probed = FALSE
        /\ plan = [ping |-> None, review |-> None]
        /\ applied = None

Timer(t) == Settled(t, tx, pa, app, flight, pulse, probed, plan)
\* a send leaves on the active path (which it moves) or on a standby path (which it does not)
SendData(t) == \E q \in {pa, t} : Settled(t, t, q, app, TRUE, pulse, probed, plan)
SendAck(t) == \E q \in {pa, t} : Settled(t, t, q, app, flight, pulse, probed, plan)
\* a packet received moves the active path's last packet only when it came on the active path
Recv(t) == \E q \in {pa, t} : Settled(t, tx, q, app, flight, pulse, FALSE, plan)
Acked(t) == \E q \in {pa, t} : Settled(t, tx, q, app, FALSE, pulse, FALSE, plan)
AppData(t) == Settled(t, tx, pa, t, flight, pulse, probed, plan)
SetPulse(t, on) == Settled(t, tx, pa, app, flight, on, probed, [plan EXCEPT !.ping = None])
\* a dial starts probing the session, which is then settled
Probe(t) == Settled(t, tx, pa, app, flight, pulse, TRUE, plan)
\* the probe's packet goes: run_timer's challenge is a send, on the active path or a standby one; a pulse session's
\* ping goes through the carrier, and its Command::Pulse stamps the session's send and the active path's together
ProbeSent(t) == /\ probed
                /\ IF pulse THEN Settled(t, t, t, app, flight, pulse, FALSE, plan)
                   ELSE \E q \in {pa, t} : Settled(t, t, q, app, flight, pulse, FALSE, plan)
\* the probe ends before its packet went (a lapse, a close of the dial)
ProbeEnd(t) == Settled(t, tx, pa, app, flight, pulse, FALSE, plan)

Next == \E t \in TIMES :
            /\ t >= now
            /\ \/ Timer(t)
               \/ SendData(t)
               \/ SendAck(t)
               \/ Recv(t)
               \/ Acked(t)
               \/ AppData(t)
               \/ \E on \in BOOLEAN : SetPulse(t, on)
               \/ Probe(t)
               \/ ProbeSent(t)
               \/ ProbeEnd(t)
Spec == Init /\ [][Next]_vars

Applied == ~pulse /\ ~probed => applied = Interval(plan, tx, FALSE)
PulseOff == pulse => applied = None
ProbeQuiet == probed /\ ~pulse => applied = None
ProbeDue == probed /\ pulse => plan.ping = Some(Sc(now))
Inv == Applied /\ PulseOff /\ ProbeQuiet /\ ProbeDue
\* witness (Settle_w_probe.cfg), violated once a probe of a session outside a pulse stands down a keepalive the plan
\* of the inputs has
NoProbeOverride == ~(probed /\ ~pulse /\ applied = None /\ Plan(In(now, tx, pa, app, flight)).ping.some)
=============================================================================
