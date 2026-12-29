import Pinc.Tickets

/-!
# A chain of resumptions ends one lifetime after its full handshake

The story: a node proves who it is with its long-term keys in a full handshake only; a resumption uses a ticket of the
session before. Each session gives new tickets, so without a limit a pair could resume forever. The rule of the code
(`resume_until`, `ServerTickets::issue_batch`, `ClientTickets::accept_batch`): a full handshake at `f` lets its session
be resumed until `f` plus the node's ticket lifetime, and a resumed session only until the ticket it was opened with
expires. Times are the code's `u64` nanoseconds, which saturate (`expiryOf`). This file follows one node through a
chain of any length and any times, with a peer that may say anything
(`TicketChain.tla` checks two nodes together, their stores and the tickets under way, for short chains).
-/

namespace Pinc.TicketChain
open Pinc.Tickets

/-- One node's view of a chain: `Chain life f n at_ untl` says that after a full handshake at `f`, with the node's own
ticket lifetime `life` (seconds), `n` resumptions followed, the last session was opened at `at_`, and this node lets it
be resumed until `untl`. -/
inductive Chain (life f : Nat) : Nat → Nat → Nat → Prop
  /-- The full handshake starts the chain. -/
  | full : Chain life f 0 f (expiryOf f life)
  /-- The peer dialed, at `t`, with a ticket this node issued: its copy expires when the session's right to resume does
  (`issue_batch`), and it is not taken after that. -/
  | served {n at_ untl t : Nat} : Chain life f n at_ untl → t ≤ untl → Chain life f (n + 1) t untl
  /-- This node dialed, at `t`, with a ticket the peer issued: it came at `got` and said it lives `said` seconds,
  whatever the peer wrote there; the node kept it until `clientExpiry` (`accept_batch`) and does not use it after
  that. -/
  | dialed {n at_ untl t got said : Nat} : Chain life f n at_ untl → t ≤ clientExpiry got said untl →
      Chain life f (n + 1) t (clientExpiry got said untl)

/-- However long the chain, the node's right to resume never reaches past one lifetime after the full handshake. -/
theorem until_bounded {life f n at_ untl : Nat} (h : Chain life f n at_ untl) : untl ≤ expiryOf f life := by
  induction h with
  | full => exact Nat.le_refl _
  | served _ _ ih => exact ih
  | dialed _ _ ih => exact Nat.le_trans (clientExpiry_le _ _ _) ih

/-- A chain ends: every resumption this node takes part in happens at most one of its own ticket lifetimes after the
full handshake the chain began with, for a chain of any length and whatever the peer says about its tickets. -/
theorem chain_ends {life f n at_ untl : Nat} (hf : f ≤ u64Max) (h : Chain life f n at_ untl) :
    at_ ≤ expiryOf f life := by
  cases h with
  | full => unfold expiryOf; omega
  | served h' ht => exact Nat.le_trans ht (until_bounded h')
  | dialed h' ht => exact Nat.le_trans ht (Nat.le_trans (clientExpiry_le _ _ _) (until_bounded h'))

/-- The bound speaks about real chains: a chain of any length exists, up to the last instant of the lifetime. (The code
gives no ticket in the last second, `Tickets.issue_too_late`; `Chain` leaves that out, which only allows more.) -/
theorem chain_reaches (life f n : Nat) : Chain life f (n + 1) (expiryOf f life) (expiryOf f life) := by
  induction n with
  | zero => exact .served .full (Nat.le_refl _)
  | succ n ih => exact .served ih (Nat.le_refl _)

/-- Without the inherited end (a new lifetime at each resumption) there is no bound: such a chain passes every time. -/
inductive FreshChain (life f : Nat) : Nat → Prop
  | full : FreshChain life f f
  | resume {at_ t : Nat} : FreshChain life f at_ → t ≤ expiryOf at_ life → FreshChain life f t

/-- The planted bug: with a lifetime of at least a second, a node that gives each resumed session a new lifetime takes
part in resumptions at any time after the full handshake, to the end of the clock. -/
theorem fresh_never_ends (life f t : Nat) (hl : 0 < life) (hf : f ≤ t) (ht : t ≤ u64Max) : FreshChain life f t := by
  have hs : ∀ a, a + 1 ≤ u64Max → a + 1 ≤ expiryOf a life := by
    intro a ha
    have : 0 < life * nsPerS := Nat.mul_pos hl (by simp [nsPerS])
    unfold expiryOf; omega
  have hk : ∀ k, f + k ≤ u64Max → FreshChain life f (f + k) := by
    intro k
    induction k with
    | zero => intro _; exact .full
    | succ k ih => intro h; exact .resume (ih (by omega)) (hs _ (by omega))
  have := hk (t - f) (by omega)
  rwa [Nat.add_sub_cancel' hf] at this

#audit_axioms Pinc.TicketChain.until_bounded
#audit_axioms Pinc.TicketChain.chain_ends
#audit_axioms Pinc.TicketChain.chain_reaches
#audit_axioms Pinc.TicketChain.fresh_never_ends

end Pinc.TicketChain
