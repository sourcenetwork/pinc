import Pinc.Axioms

/-!
# The quota of each member of the relay

`relay/members.rs` `Usage::charge`, `set_quota` and `quota_at`, and the sweep of `handle_timeout` in
`relay/clients.rs`, of `pinc-connect`, as functions on one metered session: the operators `Charge`, `SetQuota`,
`QuotaAt` and `Sweep` of `proofs/tla/ConnectRelayQuotaOps.tla`. The meter is the same for a carrier (`clients.rs`
`charge`) and for a registered UDP session (`members.rs` `charge_tunnel`, an SPU datagram through the tunnel), so the
theorems on `charge` and `set` hold for both; the sweep is the carriers' only. A session is charged against its own
quota; a quota the host sets applies from the session's next window.

* `charge_own` (an accepted frame leaves the window total within the bytes of the session's own quota of that window,
  and the total grows by the frame), `charge_refused` (a refused frame changes neither total and counts one refusal),
  `charge_inv` (the window total stays within the quota in force), `charge_total` (the total over every window never
  falls, through every window restart).
* `set_waits` (a frame in the running window gets the answer it would have had without the change) and `set_applies`
  (the first frame after the window ended is judged by the new quota).
* `sweep_own` (a session is kept by the sweep exactly when it is younger than the session limit of the quota in force).
-/

namespace Pinc.ConnectRelayQuota

/-- A quota: bytes per window, the window's length, the session time limit. -/
structure Quota where
  b : Nat
  w : Nat
  s : Nat
  deriving DecidableEq, Repr

/-- One session: when it opened, its window start and bytes, the quota of the running window and the next one, the
total bytes and the refusals. -/
structure Sess where
  op : Nat
  ws : Nat
  wb : Nat
  q : Quota
  nx : Quota
  tot : Nat
  rf : Nat
  deriving DecidableEq, Repr

/-- `quota_at`: the quota in force at `now`. -/
def quotaAt (c : Sess) (now : Nat) : Quota := if now - c.ws ≥ c.q.w then c.nx else c.q

/-- The window restart of `charge`: a new window, with the next quota, once the running one has ended. -/
def roll (c : Sess) (now : Nat) : Sess := if now - c.ws ≥ c.q.w then { c with ws := now, wb := 0, q := c.nx } else c

/-- `charge`: the session after a frame of `bytes`, and whether it was accepted. -/
def charge (c : Sess) (now bytes : Nat) : Sess × Bool :=
  if (roll c now).wb + bytes > (roll c now).q.b then ({ roll c now with rf := (roll c now).rf + 1 }, false)
  else ({ roll c now with wb := (roll c now).wb + bytes, tot := (roll c now).tot + bytes }, true)

/-- `set_quota`: the next window's quota. -/
def setQuota (c : Sess) (q : Quota) : Sess := { c with nx := q }

/-- The sweep keeps a session younger than the session limit of the quota in force. -/
def keep (c : Sess) (now : Nat) : Bool := now - c.op < (quotaAt c now).s

theorem roll_q (c : Sess) (now : Nat) : (roll c now).q = quotaAt c now := by
  unfold roll quotaAt; split <;> rfl

theorem charge_own (c : Sess) (now bytes : Nat) (h : (charge c now bytes).2 = true) :
    (charge c now bytes).1.wb ≤ (quotaAt c now).b ∧ (charge c now bytes).1.q = quotaAt c now ∧
    (charge c now bytes).1.tot = c.tot + bytes := by
  unfold charge at *
  by_cases hc : (roll c now).wb + bytes > (roll c now).q.b
  · simp [hc] at h
  · simp only [hc, ite_false]
    have ht : (roll c now).tot = c.tot := by unfold roll; split <;> rfl
    refine ⟨?_, roll_q c now, by simp [ht]⟩
    rw [← roll_q]; show (roll c now).wb + bytes ≤ (roll c now).q.b; omega

theorem charge_refused (c : Sess) (now bytes : Nat) (h : (charge c now bytes).2 = false) :
    (charge c now bytes).1.wb = (roll c now).wb ∧ (charge c now bytes).1.tot = c.tot ∧
    (charge c now bytes).1.rf = c.rf + 1 := by
  unfold charge at *
  by_cases hc : (roll c now).wb + bytes > (roll c now).q.b
  · simp only [hc, ite_true]
    have ht : (roll c now).tot = c.tot ∧ (roll c now).rf = c.rf := by unfold roll; split <;> exact ⟨rfl, rfl⟩
    simp [ht.1, ht.2]
  · simp [hc] at h

theorem charge_inv (c : Sess) (now bytes : Nat) (h : c.wb ≤ c.q.b) :
    (charge c now bytes).1.wb ≤ (charge c now bytes).1.q.b := by
  have hr : (roll c now).wb ≤ (roll c now).q.b := by
    unfold roll; split
    · simp
    · exact h
  unfold charge
  by_cases hc : (roll c now).wb + bytes > (roll c now).q.b
  · simp only [hc, ite_true]; exact hr
  · simp only [hc, ite_false]; omega

theorem charge_total (c : Sess) (now bytes : Nat) : c.tot ≤ (charge c now bytes).1.tot := by
  have ht : (roll c now).tot = c.tot := by unfold roll; split <;> rfl
  unfold charge
  split <;> simp [ht]

/-- A change inside the running window changes no answer of that window, nor what the window counts. -/
theorem set_waits (c : Sess) (q : Quota) (now bytes : Nat) (h : now - c.ws < c.q.w) :
    (charge (setQuota c q) now bytes).2 = (charge c now bytes).2 ∧
    (charge (setQuota c q) now bytes).1.wb = (charge c now bytes).1.wb := by
  have hn : ¬ now - c.ws ≥ c.q.w := by omega
  simp [charge, roll, setQuota, hn]
  split <;> simp

/-- The first frame after the running window ended is judged by the new quota, in a window that starts with it. -/
theorem set_applies (c : Sess) (q : Quota) (now bytes : Nat) (h : c.q.w ≤ now - c.ws) :
    (charge (setQuota c q) now bytes).2 = decide (bytes ≤ q.b) ∧ (charge (setQuota c q) now bytes).1.q = q ∧
    (charge (setQuota c q) now bytes).1.ws = now := by
  have hn : now - c.ws ≥ c.q.w := h
  simp only [charge, roll, setQuota, hn, ite_true]
  by_cases hb : bytes ≤ q.b
  · have : ¬ q.b < bytes := by omega
    simp [this, hb]
  · have : q.b < bytes := by omega
    simp [this, hb]

theorem sweep_own (c : Sess) (now : Nat) : keep c now = true ↔ now - c.op < (quotaAt c now).s := by
  simp [keep]

end Pinc.ConnectRelayQuota

#audit_axioms Pinc.ConnectRelayQuota.charge_own
#audit_axioms Pinc.ConnectRelayQuota.charge_refused
#audit_axioms Pinc.ConnectRelayQuota.charge_inv
#audit_axioms Pinc.ConnectRelayQuota.charge_total
#audit_axioms Pinc.ConnectRelayQuota.set_waits
#audit_axioms Pinc.ConnectRelayQuota.set_applies
#audit_axioms Pinc.ConnectRelayQuota.sweep_own
