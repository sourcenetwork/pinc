-------------------------- MODULE ConnectRelayQuota --------------------------
(***************************************************************************)
(* The quota of each member of the relay (ConnectRelayQuotaOps.tla), as a *)
(* system: the host opens carriers with a quota of its own or the          *)
(* relay-wide one D, registers members' UDP sessions with a quota, changes *)
(* the quota of a member, closes carriers and ends UDP sessions, the       *)
(* members send frames on their carriers and SPU datagrams through the     *)
(* tunnel, and the timer sweeps, at the instants of Times. A session is a  *)
(* carrier <<n, "c">> or a registered UDP session <<n, "t">>. Invariants:  *)
(*  OwnQuota   no session's window total exceeds its own quota's bytes     *)
(*  Counted    a session's total is the sum of the bytes accepted since it *)
(*             opened and its refusals the packets refused since then (the *)
(*             total survives every window restart)                        *)
(*  SetWaits   a packet in the window that was running when its quota was  *)
(*             changed is judged by the old quota, and a packet of a later *)
(*             window by the new one                                       *)
(*  OwnTime    right after a sweep no carrier is as old as the session     *)
(*             limit of the quota in force                                 *)
(*  Bound      at most C carriers and C UDP rows, so at most 2C rows of    *)
(*             counters, and only UDP rows are registered                  *)
(* Witnesses: Rule "shared" (every node charged against D, the code before *)
(* the per-member quota) violates OwnQuota; Rule "now" (a new quota cuts   *)
(* into the running window) violates SetWaits; Rule "free" (the tunnel is  *)
(* not charged, the code before it was metered) violates Counted.          *)
(***************************************************************************)
EXTENDS Integers, FiniteSets, TLC
CONSTANTS Nodes, C, Times, Lens, Depth, Rule
VARIABLES R, clock, steps, acc, ref, pend, waits, swept
vars == <<R, clock, steps, acc, ref, pend, waits, swept>>
INSTANCE ConnectRelayQuotaOps

\* the relay-wide quota (Limits::quota) and the quotas the host gives: one smaller and one larger in every field
D == [b |-> 2, w |-> 2, s |-> 4]
Qs == {[b |-> 1, w |-> 2, s |-> 2], [b |-> 3, w |-> 3, s |-> 6]}

None == [ws |-> -1]
Keys == Nodes \X {"c", "t"}
Live(S) == {<<n, "c">> : n \in DOMAIN S.cd} \cup {<<n, "t">> : n \in DOMAIN S.um}
Sess(S, k) == IF k[2] = "c" THEN S.cd[k[1]] ELSE S.um[k[1]]

Init == /\ R = NewRelay /\ clock = 0 /\ steps = 0
        /\ acc = [k \in Keys |-> 0] /\ ref = [k \in Keys |-> 0] /\ pend = [k \in Keys |-> None] /\ waits = TRUE
        /\ swept = FALSE

Count(f, k, by) == [f EXCEPT ![k] = @ + by]
\* a session that is not open has no ghost; a new one starts from zero
Fresh(S, f, v) == [k \in Keys |-> IF k \in Live(S) THEN f[k] ELSE v]

\* the ghost of a change of the quota of the sessions ks: the window running when it was made, the quota it judged
\* and the new one
Changed(ks, q) == [k \in Keys |-> IF k \notin ks THEN pend[k]
                                 ELSE IF pend[k].ws = Sess(R, k).ws THEN [pend[k] EXCEPT !.nw = q]
                                 ELSE [ws |-> Sess(R, k).ws, old |-> Sess(R, k).q, nw |-> q]]

\* a packet of len charged to the open session k at t with the answer res: the ghosts, and whether it was judged by
\* the quota of its window
Charged(k, t, len, res) ==
    LET c == Sess(R, k)
        p == pend[k]
        new == Sat(t - c.ws) >= c.q.w
        base == IF new THEN 0 ELSE c.wb
    IN /\ acc' = IF res = "ok" THEN Count(acc, k, len) ELSE acc
       /\ ref' = IF res = "quota" THEN Count(ref, k, 1) ELSE ref
       /\ waits' = IF p.ws = -1 THEN TRUE
                   ELSE IF ~new /\ c.ws = p.ws THEN (res = "ok") = (base + len <= p.old.b)
                   ELSE (res = "ok") = (base + len <= p.nw.b)
       \* a window that started with or after the change ends the ghost
       /\ pend' = IF p.ws # -1 /\ new THEN [pend EXCEPT ![k] = None] ELSE pend

OpenA(t, n, q) ==
    LET o == Open(C, R, t, n, q)
        k == <<n, "c">>
    IN /\ R' = o.R
       /\ acc' = IF o.ok THEN [acc EXCEPT ![k] = 0] ELSE acc
       /\ ref' = IF o.ok THEN [ref EXCEPT ![k] = 0] ELSE ref
       /\ pend' = IF o.ok THEN [pend EXCEPT ![k] = None] ELSE pend
       /\ waits' = TRUE

CloseA(t, n, sid) ==
    /\ R' = Close(R, n, sid) /\ UNCHANGED <<acc, ref>> /\ waits' = TRUE /\ pend' = Fresh(R', pend, None)

SetA(t, n, q) ==
    LET s == SetQuota(R, n, q, Rule)
    IN /\ R' = s.R /\ UNCHANGED <<acc, ref>> /\ waits' = TRUE
       /\ pend' = IF s.ok THEN Changed({k \in Live(R) : k[1] = n}, q) ELSE pend

FrameA(t, n, len) ==
    /\ n \in DOMAIN R.cd
    /\ LET f == Frame(R, t, n, R.cd[n].id, len, Rule, D)
       IN R' = f.R /\ Charged(<<n, "c">>, t, len, f.res)

\* a registration of a registered session is a change of its quota; of a new one, a session from zero
UdpOpenA(t, n, q) ==
    LET o == UdpOpen(C, R, t, n, q)
        k == <<n, "t">>
    IN /\ R' = o.R /\ waits' = TRUE
       /\ IF k \in Live(R) THEN UNCHANGED <<acc, ref>> /\ pend' = Changed({k}, q)
          ELSE /\ acc' = [acc EXCEPT ![k] = 0] /\ ref' = [ref EXCEPT ![k] = 0] /\ pend' = [pend EXCEPT ![k] = None]

UdpGoneA(n) == R' = UdpGone(R, n) /\ UNCHANGED <<acc, ref>> /\ waits' = TRUE /\ pend' = Fresh(R', pend, None)

\* an SPU datagram from any member: charged only if its UDP session is registered
SpuA(t, n, len) ==
    LET s == Spu(C, R, t, n, len, Rule, D)
    IN /\ R' = s.R
       /\ IF n \in DOMAIN R.um THEN Charged(<<n, "t">>, t, len, s.res)
          ELSE UNCHANGED <<acc, ref, pend>> /\ waits' = TRUE

\* swept: this call ran the sweep (at most once per SWEEP)
SweepA(t) ==
    /\ R' = Sweep(R, t, Rule, D) /\ UNCHANGED <<acc, ref>> /\ waits' = TRUE /\ swept' = (Sat(t - R.ls) >= SWEEP)
    /\ pend' = Fresh(R', pend, None)

Next == \E t \in Times : t >= clock /\ clock' = t /\ steps' = steps + 1 /\
        \/ (\E n \in Nodes, q \in Qs \cup {D} : OpenA(t, n, q)) /\ swept' = FALSE
        \/ (\E n \in DOMAIN R.cd : CloseA(t, n, R.cd[n].id)) /\ swept' = FALSE
        \/ (\E n \in DOMAIN R.cd \cup DOMAIN R.um, q \in Qs \cup {D} : SetA(t, n, q)) /\ swept' = FALSE
        \/ (\E n \in DOMAIN R.cd, len \in Lens : FrameA(t, n, len)) /\ swept' = FALSE
        \/ (\E n \in Nodes, q \in Qs \cup {D} : UdpOpenA(t, n, q)) /\ swept' = FALSE
        \/ (\E n \in R.ud : UdpGoneA(n)) /\ swept' = FALSE
        \/ (\E n \in Nodes, len \in Lens : SpuA(t, n, len)) /\ swept' = FALSE
        \/ SweepA(t)

Spec == Init /\ [][Next]_vars

OwnQuota == \A k \in Live(R) : Sess(R, k).wb <= Sess(R, k).q.b
Counted == \A k \in Live(R) : Sess(R, k).tot = acc[k] /\ Sess(R, k).rf = ref[k] /\ Sess(R, k).wb <= Sess(R, k).tot
SetWaits == waits
OwnTime == swept => \A n \in DOMAIN R.cd : Sat(clock - R.cd[n].op) < QuotaAt(R.cd[n], clock).s
Bound == Cardinality(DOMAIN R.cd) <= C /\ Cardinality(R.ud) <= C /\ DOMAIN R.um \subseteq R.ud
\* a bounded model check: calls up to a depth of Depth
Small == steps < Depth
=============================================================================
