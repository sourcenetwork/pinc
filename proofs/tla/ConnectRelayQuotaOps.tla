------------------------ MODULE ConnectRelayQuotaOps ------------------------
(***************************************************************************)
(* The quota of each member of the relay of pinc-connect/src/relay         *)
(* (clients.rs carrier_opened_with, carrier_closed, charge and the sweep   *)
(* of handle_timeout; members.rs udp_opened, charge_tunnel, set_quota,     *)
(* Usage::charge, quota_at; route.rs stamp, udp_gone; discovery.rs         *)
(* datagram, the SPU case), as pure operators: each takes the state R and  *)
(* the call and returns the new state and the answer.                      *)
(*                                                                         *)
(* A session is [id, op, ws, wb, q, nx, tot, rf]: its session id, when it  *)
(* opened, when its byte window started, the bytes charged in the window,  *)
(* the quota of the running window, the quota from the next window on,     *)
(* the bytes charged since it opened and the frames refused for the byte   *)
(* limit. A quota is [b, w, s]: bytes per window, the window's length and  *)
(* the session time limit. R.cd maps a node to its session; the session    *)
(* table of the code is the exact Table of ConnectTableOps.tla, of which   *)
(* only the map is observed here (a new node is refused when C nodes hold  *)
(* a session, a node with a session is replaced); R.ns is the next session *)
(* id and R.ls the time of the last sweep.                                 *)
(*                                                                         *)
(* A UDP session is in R.ud, the nodes of the UDP table (at most cap of    *)
(* them); R.um maps the registered ones to their meter, a session record   *)
(* without id. A stamp keeps a registered meter; an SPU datagram from an   *)
(* unregistered member is not charged.                                     *)
(*                                                                         *)
(* Time is in whole seconds, the unit of the trace (the code works in      *)
(* nanoseconds; every comparison is the same at that scale). The rest of   *)
(* the relay (routing, the mailbox, records, sleep) is ConnectRelayOps.tla, *)
(* whose sessions all carry the relay-wide quota.                          *)
(*                                                                         *)
(* For the witnesses only, the rule rl: "shared" charges every node        *)
(* against the relay-wide quota d (the code before the per-member quota),  *)
(* "now" applies a new quota inside the running window, "free" charges no  *)
(* tunnel upload (the code before the tunnel was metered).                 *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

SWEEP == 1   \* SWEEP_NS

Sat(x) == IF x < 0 THEN 0 ELSE x
Put(f, k, v) == [x \in DOMAIN f \cup {k} |-> IF x = k THEN v ELSE f[x]]
Del(f, k) == [x \in DOMAIN f \ {k} |-> f[x]]

NewRelay == [cd |-> [x \in {} |-> 0], ns |-> 0, ls |-> 0, ud |-> {}, um |-> [x \in {} |-> 0]]
Meter(now, q) == [op |-> now, ws |-> now, wb |-> 0, q |-> q, nx |-> q, tot |-> 0, rf |-> 0]

(* members.rs Usage::quota_at: the quota in force at now, the next one once the running window has ended *)
QuotaAt(c, now) == IF Sat(now - c.ws) >= c.q.w THEN c.nx ELSE c.q

(* clients.rs carrier_opened_with: a newer session replaces the node's older one; a new node needs a free slot *)
Open(cap, R, now, n, q) ==
    IF n \notin DOMAIN R.cd /\ Cardinality(DOMAIN R.cd) >= cap THEN [R |-> R, ok |-> FALSE]
    ELSE [R |-> [R EXCEPT !.cd = Put(R.cd, n, [id |-> R.ns, op |-> now, ws |-> now, wb |-> 0, q |-> q, nx |-> q,
                                                tot |-> 0, rf |-> 0]),
                          !.ns = R.ns + 1],
          ok |-> TRUE]

(* clients.rs carrier_closed: ignored unless sid is the node's current session *)
Close(R, n, sid) == IF n \in DOMAIN R.cd /\ R.cd[n].id = sid THEN [R EXCEPT !.cd = Del(R.cd, n)] ELSE R

(* members.rs set_quota: a carrier and a registered UDP session of the node both take it *)
Set1(c, q, rl) == IF rl = "now" THEN [c EXCEPT !.nx = q, !.q = q] ELSE [c EXCEPT !.nx = q]
SetQuota(R, n, q, rl) ==
    IF n \notin DOMAIN R.cd \cup DOMAIN R.um THEN [R |-> R, ok |-> FALSE]
    ELSE [R |-> [R EXCEPT !.cd = [k \in DOMAIN R.cd |-> IF k = n THEN Set1(R.cd[k], q, rl) ELSE R.cd[k]],
                          !.um = [k \in DOMAIN R.um |-> IF k = n THEN Set1(R.um[k], q, rl) ELSE R.um[k]]],
          ok |-> TRUE]

(* members.rs Usage::charge, for bytes > 0: a window that ended starts again with the next quota *)
Charge(c, now, bytes, rl, d) ==
    LET c1 == IF Sat(now - c.ws) >= c.q.w THEN [c EXCEPT !.ws = now, !.wb = 0, !.q = c.nx] ELSE c
        lim == IF rl = "shared" THEN d.b ELSE c1.q.b
        nxt == c1.wb + bytes
    IN IF nxt > lim THEN [c |-> [c1 EXCEPT !.rf = c1.rf + 1], ok |-> FALSE]
       ELSE [c |-> [c1 EXCEPT !.wb = nxt, !.tot = c1.tot + bytes], ok |-> TRUE]

(* clients.rs carrier_frame then charge, for a frame of bytes > 0 on session sid: "ok", "quota" or "stale" *)
Frame(R, now, n, sid, bytes, rl, d) ==
    IF n \notin DOMAIN R.cd \/ R.cd[n].id # sid THEN [R |-> R, res |-> "stale"]
    ELSE LET g == Charge(R.cd[n], now, bytes, rl, d)
         IN [R |-> [R EXCEPT !.cd[n] = g.c], res |-> IF g.ok THEN "ok" ELSE "quota"]

(* route.rs stamp: a node already in the UDP table keeps its row (and meter); a new one needs room, and a full
   table keeps no stamp *)
Stamp(cap, R, n) == IF n \in R.ud \/ Cardinality(R.ud) >= cap THEN R ELSE [R EXCEPT !.ud = @ \cup {n}]

(* members.rs udp_opened: a registered session keeps its meter and takes q from its next window *)
UdpOpen(cap, R, now, n, q) ==
    IF n \in DOMAIN R.um THEN [R |-> [R EXCEPT !.um[n].nx = q], ok |-> TRUE]
    ELSE IF n \notin R.ud /\ Cardinality(R.ud) >= cap THEN [R |-> R, ok |-> FALSE]
    ELSE [R |-> [R EXCEPT !.ud = @ \cup {n}, !.um = Put(R.um, n, Meter(now, q))], ok |-> TRUE]

(* route.rs udp_gone *)
UdpGone(R, n) == [R EXCEPT !.ud = @ \ {n}, !.um = Del(R.um, n)]

(* discovery.rs datagram, an SPU of bytes > 0 from the validated member n: the stamp, then members.rs
   charge_tunnel: "ok" (the routing that follows is ConnectRelayOps.tla's) or "quota" *)
Spu(cap, R, now, n, bytes, rl, d) ==
    LET R1 == Stamp(cap, R, n)
    IN IF n \notin DOMAIN R1.um \/ rl = "free" THEN [R |-> R1, res |-> "ok"]
       ELSE LET g == Charge(R1.um[n], now, bytes, rl, d)
            IN [R |-> [R1 EXCEPT !.um[n] = g.c], res |-> IF g.ok THEN "ok" ELSE "quota"]

(* clients.rs handle_timeout, the sessions: at most once per SWEEP, a session as old as the session limit of the
   quota in force at now is closed *)
Sweep(R, now, rl, d) ==
    IF Sat(now - R.ls) < SWEEP THEN R
    ELSE LET lim(c) == IF rl = "shared" THEN d.s ELSE QuotaAt(c, now).s
             keep == {k \in DOMAIN R.cd : Sat(now - R.cd[k].op) < lim(R.cd[k])}
         IN [R EXCEPT !.cd = [k \in keep |-> R.cd[k]], !.ls = now]
=============================================================================
