-------------------------- MODULE FacadeRoleClockOps --------------------------
(***************************************************************************)
(* The relay clock of an Endpoint that carries the relay role, step for    *)
(* step: crates/pinc/src/endpoint.rs assemble (the wall clock is asked     *)
(* once; zero refuses the role; the role's clock origin is the wall clock  *)
(* itself), drive.rs first_instant (the endpoint clock starts at the wall  *)
(* clock, at T0 at least), now() (that plus the time since the endpoint    *)
(* started), role_clock (the origin plus the endpoint clock past its       *)
(* start, saturating), endpoint_clock (a relay deadline taken back to the  *)
(* endpoint clock, its start plus the deadline's time past the origin,     *)
(* saturating), drive/role_io.rs role_task                                 *)
(* (restore at the relay clock), and pinc-connect relay/mod.rs             *)
(* restore_held (a kept packet older than the mailbox age is refused).     *)
(* FacadeRoleClock.tla checks them; TraceFacadeRoleClock.tla replays a     *)
(* test on the real code.                                                  *)
(*                                                                         *)
(* Times are in one unit; MAX stands for u64::MAX.                         *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS T0,  \* the earliest start of the endpoint clock (drive.rs T0)
          MAX, \* the largest clock value
          AGE  \* Limits.mailbox_max_age_ns

Min(a, b) == IF a < b THEN a ELSE b
SatSub(a, b) == IF a > b THEN a - b ELSE 0
SatAdd(a, b) == Min(a + b, MAX)

\* assemble: the origin of the relay clock for a wall clock w (refused when w = 0)
Origin(w) == w
\* the start of the endpoint clock (drive.rs first_instant)
First(org) == IF org > T0 THEN org ELSE T0
\* the endpoint clock after el units, and the relay clock (drive.rs role_clock)
EpNow(org, el) == SatAdd(First(org), el)
RoleClock(org, now) == SatAdd(org, SatSub(now, First(org)))
RelayNow(org, el) == RoleClock(org, EpNow(org, el))
\* role_serve: the endpoint deadline of a relay deadline d (drive.rs endpoint_clock)
EpDeadline(d, org) == SatAdd(First(org), SatSub(d, org))
\* restore_held: the kept packets (by arrival time) a restore at relay clock t takes
Taken(kept, t) == {a \in kept : SatSub(t, a) < AGE}
=============================================================================
