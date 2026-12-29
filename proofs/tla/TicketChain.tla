----------------------------- MODULE TicketChain -----------------------------
(***************************************************************************)
(* How long two nodes can keep resuming before they must run a full        *)
(* handshake again.                                                        *)
(*                                                                         *)
(* The story: two nodes, 1 and 2, talk. A full handshake proves who they   *)
(* are with their long-term keys. A resumption skips that proof: it uses a *)
(* ticket from the session before. Every session gives new tickets, so a   *)
(* pair that redials often could resume forever and never prove who it is  *)
(* again. That must not happen: each node has a ticket lifetime (24 hours  *)
(* by default) and no resumption it takes part in may happen later than    *)
(* one such lifetime after the last full handshake.                        *)
(*                                                                         *)
(* The rule of the code (crates/pinc-security): a session carries the time *)
(* until which it may be resumed (Established::resume_until). A full       *)
(* handshake sets it to now + the node's own lifetime (resume_until in     *)
(* tickets.rs, called by initiator.rs and responder.rs); a resumed session *)
(* inherits the expiry of the ticket it was opened with. A ticket issued   *)
(* in a session expires at that time in the store of its issuer            *)
(* (ServerTickets::issue_batch) and tells the peer the whole seconds left; *)
(* the peer keeps it that long, but never past its own resume_until        *)
(* (ClientTickets::accept_batch).                                          *)
(*                                                                         *)
(* What can happen: either node dials, with a ticket or without; either    *)
(* node issues a ticket in the current session; the ticket travels for any *)
(* time before the other side takes it in; the clock ticks. The nodes may  *)
(* have different lifetimes, and a node can be faulty or a different       *)
(* implementation: Fresh nodes start a new lifetime at every resumption,   *)
(* Uncapped nodes believe the lifetime the peer writes in a ticket, Liars  *)
(* write any lifetime they like.                                           *)
(*                                                                         *)
(* A node can also restart: its session and the tickets it issued are      *)
(* gone, and it loads the ticket it kept for dialing (pinc-core state.rs   *)
(* export_state, restore_state). The expiry in the saved bytes is a time   *)
(* of the clock that ran before. The code starts the next clock at the     *)
(* wall clock (pinc drive.rs first_instant), so the number still means the *)
(* same time. Resets nodes start the clock over and read the number by it. *)
(*                                                                         *)
(* What must never happen (ChainEnds): a node that follows the rule (Good) *)
(* takes part in a resumption later than one own lifetime after the full   *)
(* handshake the chain began with, whatever the other node does.           *)
(*                                                                         *)
(* Not modelled: a wall clock set back while a node is off (its tickets    *)
(* live longer by that much on its side), clocks that run at different speeds (every bound is on a  *)
(* node's own clock and one clock stands for both), full stores (a ticket  *)
(* that is evicted only ends a chain earlier) and the cryptography (see    *)
(* Handshake.tla).                                                         *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS L1, L2,      \* the ticket lifetimes of node 1 and node 2
          MaxClock,    \* the clock stops here
          MaxTickets,  \* tickets issued in one behaviour at most
          Good,        \* the nodes the property speaks about
          Fresh,       \* nodes that start a new lifetime at a resumption
          Uncapped,    \* nodes that believe the lifetime in a ticket
          Liars,       \* nodes that write any lifetime in a ticket
          Resets       \* nodes whose clock starts over at zero when they restart

Nodes == {1, 2}
Other(n) == 3 - n                         \* the peer of a node
Life(n) == IF n = 1 THEN L1 ELSE L2       \* the lifetime a node is set to
Min(a, b) == IF a < b THEN a ELSE b       \* the smaller of two numbers

VARIABLES now,    \* the clock
          sess,   \* the current session: when its chain began (born), when it was opened (at), how many resumptions the
                  \* chain has had (n), and until when each node lets it be resumed (until)
          srv,    \* the tickets each node issued and still holds: id, expiry, the full handshake they descend from and how
                  \* many resumptions lie between it and the session they were issued in
          wire,   \* tickets on their way to each node: id and the lifetime written in them
          cli,    \* the one ticket each node keeps for dialing the other (a set of at most one)
          issued  \* how many tickets were issued so far; also gives each its id
vars == <<now, sess, srv, wire, cli, issued>>

NoSess == [born |-> 0, at |-> 0, n |-> -1, until |-> [m \in Nodes |-> 0]]   \* before the first handshake

Init == /\ now = 0
        /\ sess = NoSess
        /\ srv = [m \in Nodes |-> {}]
        /\ wire = [m \in Nodes |-> {}]
        /\ cli = [m \in Nodes |-> {}]
        /\ issued = 0

(* time passes *)
Tick == /\ now < MaxClock
        /\ now' = now + 1
        /\ UNCHANGED <<sess, srv, wire, cli, issued>>

(* A full handshake: a new chain begins now, and each node lets it be resumed for its own lifetime. Tickets of the old
   session that did not arrive are lost with it. *)
Full == /\ sess' = [born |-> now, at |-> now, n |-> 0, until |-> [m \in Nodes |-> now + Life(m)]]
        /\ wire' = [m \in Nodes |-> {}]
        /\ UNCHANGED <<now, srv, cli, issued>>

(* Node d dials with the ticket it keeps. The dialer drops an expired ticket, and so does the node that issued it. Both
   copies are used up. Each node's right to resume from the new session ends when its copy of the ticket expires; a
   Fresh node gives itself a whole new lifetime instead. *)
Resume(d) ==
    \E c \in cli[d], s \in srv[Other(d)] :
        /\ s.id = c.id
        /\ c.exp >= now
        /\ s.exp >= now
        /\ sess' = [born |-> s.born, at |-> now, n |-> s.n + 1,
                    until |-> [m \in Nodes |-> IF m \in Fresh THEN now + Life(m)
                                               ELSE IF m = d THEN c.exp ELSE s.exp]]
        /\ cli' = [cli EXCEPT ![d] = {}]
        /\ srv' = [srv EXCEPT ![Other(d)] = @ \ {s}]
        /\ wire' = [m \in Nodes |-> {}]
        /\ UNCHANGED <<now, issued>>

(* Node m issues a ticket in the current session. With no whole second left it issues none. Its own copy expires when
   its right to resume does; the lifetime it writes is what is left of that, and a liar writes anything. *)
Issue(m) ==
    /\ sess.n >= 0
    /\ issued < MaxTickets
    /\ sess.until[m] - now >= 1
    /\ issued' = issued + 1
    /\ srv' = [srv EXCEPT ![m] = @ \cup {[id |-> issued + 1, exp |-> sess.until[m], born |-> sess.born, n |-> sess.n]}]
    /\ \E life \in (IF m \in Liars THEN 1..MaxClock ELSE {sess.until[m] - now}) :
           wire' = [wire EXCEPT ![Other(m)] = @ \cup {[id |-> issued + 1, life |-> life]}]
    /\ UNCHANGED <<now, sess, cli>>

(* Node m takes in a ticket the peer sent; it replaces the one it kept. The lifetime counts from now, but the ticket is
   dropped when m's own right to resume this session ends (at once if it has ended); an Uncapped node skips that. *)
Accept(m) ==
    \E w \in wire[m] :
        /\ LET e == IF m \in Uncapped THEN now + w.life ELSE Min(now + w.life, sess.until[m])
           IN cli' = IF e < now THEN cli ELSE [cli EXCEPT ![m] = {[id |-> w.id, exp |-> e]}]
        /\ wire' = [wire EXCEPT ![m] = @ \ {w}]
        /\ UNCHANGED <<now, sess, srv, issued>>

(* Node m restarts. The session ends for both sides and what was under way is lost; m forgets the tickets it issued and
   keeps the one it dials with. A Resets node reads the saved expiry by a clock that starts over: in the time of this
   model its ticket then lives longer by all the time that has passed. *)
Restart(m) ==
    /\ sess.n >= 0
    /\ sess' = NoSess
    /\ srv' = [srv EXCEPT ![m] = {}]
    /\ wire' = [k \in Nodes |-> {}]
    /\ cli' = [cli EXCEPT ![m] = {[c EXCEPT !.exp = IF m \in Resets THEN @ + now ELSE @] : c \in cli[m]}]
    /\ UNCHANGED <<now, issued>>

Next == Tick \/ Full \/ \E m \in Nodes : Resume(m) \/ Issue(m) \/ Accept(m) \/ Restart(m)
Spec == Init /\ [][Next]_vars

----------------------------------------------------------------------------
(* the clock and the ticket count stay in range, and a node keeps at most one ticket for its peer *)
TypeOK == /\ now \in 0..MaxClock
          /\ issued \in 0..MaxTickets
          /\ \A m \in Nodes : Cardinality(cli[m]) <= 1
          /\ sess.born <= sess.at /\ sess.at <= now

(* The promise: a resumption a good node takes part in happens at most one of its own lifetimes after the full handshake
   the chain began with. *)
ChainEnds == sess.n > 0 => \A m \in Good : sess.at <= sess.born + Life(m)

(* Why it holds: a good node's right to resume never reaches past that point, however long the chain is. *)
UntilBounded == sess.n >= 0 => \A m \in Good : sess.until[m] <= sess.born + Life(m)

(* Witness, false on purpose: a chain of two resumptions does happen, so the promise speaks about something. *)
NoLongChain == sess.n < 2
=============================================================================
