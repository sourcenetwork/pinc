----------------------- MODULE TraceConnectRelayQuota -----------------------
(***************************************************************************)
(* Trace validation of the quota of each relay member: pinc-connect        *)
(* relay/clients.rs (carrier_opened, carrier_opened_with, carrier_closed,  *)
(* carrier_frame and charge, the sweep of handle_timeout), relay/route.rs  *)
(* (udp_heard, udp_gone), relay/discovery.rs (datagram, the SPU case) and  *)
(* relay/members.rs (udp_opened, charge_tunnel, set_quota, usage,          *)
(* members).                                                               *)
(*                                                                         *)
(* The Rust test tests/trace_connect_quota.rs runs seeded random calls on  *)
(* real relays of two session slots and three nodes and records, after    *)
(* every call, the counters and quotas of the carrier and the UDP session *)
(* of the three nodes (Relay::usage).                                      *)
(* Each call must be the step the operators of ConnectRelayQuotaOps.tla    *)
(* compute, with the recorded answer, and the state after it must be the   *)
(* recorded one: which nodes hold a carrier and a registered UDP session, *)
(* and of each when it opened, its window start and bytes, quota, next     *)
(* quota, total bytes and refusals. The session ids are not in the view;   *)
(* the model numbers them from the opens, and the closes check them.       *)
(*                                                                         *)
(* Needs the TLA+ CommunityModules (Json, IOUtils) and the environment     *)
(* variable PINC_TRACE_DIR, the directory that holds connect_quota.ndjson. *)
(***************************************************************************)
EXTENDS Integers, Sequences, FiniteSets, TLC, Json, IOUtils, TraceEnd
CONSTANTS CAP, NODES
VARIABLES i, R
vars == <<i, R>>
INSTANCE ConnectRelayQuotaOps

Trace == ndJsonDeserialize(IOEnv.PINC_TRACE_DIR \o "/connect_quota.ndjson")
Ev == Trace[i]

Q(a) == [b |-> a[1], w |-> a[2], s |-> a[3]]
\* the relay-wide quota is read only by the witness rules; "own" never reads it
NoD == [b |-> 0, w |-> 0, s |-> 0]

Same(c, v) == /\ c.op = v.since /\ c.ws = v.ws /\ c.wb = v.wb /\ c.q = Q(v.q) /\ c.nx = Q(v.nx)
              /\ c.tot = v.tot /\ c.rf = v.rf
Seen(f, v) == \A k \in 1..NODES : IF v[k].p THEN k \in DOMAIN f /\ Same(f[k], v[k]) ELSE k \notin DOMAIN f
View(R1, v) == Seen(R1.cd, [k \in 1..NODES |-> v[k].c]) /\ Seen(R1.um, [k \in 1..NODES |-> v[k].t])

NewEv == Ev.op = "new" /\ R' = NewRelay
OpenEv == Ev.op = "open" /\ LET o == Open(CAP, R, Ev.at, Ev.n, Q(Ev.q)) IN o.ok = (Ev.res = "ok") /\ R' = o.R
CloseEv == Ev.op = "close" /\ R' = Close(R, Ev.n, Ev.sid)
SetEv == Ev.op = "set" /\ LET s == SetQuota(R, Ev.n, Q(Ev.q), "own") IN s.ok = Ev.ok /\ R' = s.R
FrameEv == Ev.op = "frame" /\ LET f == Frame(R, Ev.at, Ev.n, Ev.sid, Ev.len, "own", NoD) IN f.res = Ev.res /\ R' = f.R
UOpenEv == Ev.op = "uopen" /\ LET o == UdpOpen(CAP, R, Ev.at, Ev.n, Q(Ev.q)) IN o.ok = (Ev.res = "ok") /\ R' = o.R
UGoneEv == Ev.op = "ugone" /\ R' = UdpGone(R, Ev.n)
\* route.rs udp_heard: the stamp, refused when it finds the table full
HeardEv == Ev.op = "heard" /\ R' = Stamp(CAP, R, Ev.n) /\ (Ev.res = "full") = (Ev.n \notin R'.ud)
SpuEv == Ev.op = "spu" /\ LET s == Spu(CAP, R, Ev.at, Ev.n, Ev.len, "own", NoD) IN s.res = Ev.res /\ R' = s.R
TimeEv == Ev.op = "time" /\ R' = Sweep(R, Ev.at, "own", NoD)

Init == i = 1 /\ R = NewRelay
Step == /\ i <= Len(Trace) /\ Ev.t = "q"
        /\ \/ NewEv \/ OpenEv \/ CloseEv \/ SetEv \/ FrameEv \/ UOpenEv \/ UGoneEv \/ HeardEv \/ SpuEv \/ TimeEv
        /\ View(R', Ev.post)
        /\ i' = i + 1
Finished == i > Len(Trace) /\ UNCHANGED vars
TNext == Step \/ Finished
TraceSpec == Init /\ [][TNext]_vars

\* the properties of ConnectRelayQuota.tla that a state states by itself, on every recorded state
Inv == /\ \A n \in DOMAIN R.cd : R.cd[n].wb <= R.cd[n].q.b /\ R.cd[n].wb <= R.cd[n].tot
       /\ \A n \in DOMAIN R.um : R.um[n].wb <= R.um[n].q.b /\ R.um[n].wb <= R.um[n].tot
       /\ Cardinality(DOMAIN R.cd) <= CAP /\ Cardinality(R.ud) <= CAP /\ DOMAIN R.um \subseteq R.ud
\* the end check (TraceEnd.tla): some behaviour consumed every line of a trace that has one
ReplayAtEnd == ReplaySeen(i > Len(Trace))
ReplayEnded == ReplayRead(Len(Trace))
=============================================================================
