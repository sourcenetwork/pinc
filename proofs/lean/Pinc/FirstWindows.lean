import Pinc.TransportCc

/-!
# The budget of first windows (pinc#427)

A model of `pinc-core` `first.rs`: a responder answers a first flight only while the initial windows
(`initialCwnd`, the 44,000 bytes of `Pinc.TransportCc`) of the sessions it answered and has not heard out fit its
budget. The budget is never below one window, so with nothing reserved the next answer always goes (a dialer alone is
never held), and the reserved bytes never pass the budget. Answers to unvalidated first flights (no opened retry token,
no resumption) share half the budget, at least one window, and wait behind the validated ones, which may use all of
it: a flood that never finishes holds that half and no more. `Pinc.TransportCc` is unchanged: the dialer's initial
window is the reference's.
-/

namespace Pinc.FirstWindows

open Pinc.TransportCc

/-- `first_cap`: the configured budget, at least one initial window; 0 is off. -/
def firstCap (b : Nat) : Nat := if b = 0 then 0 else max b initialCwnd

/-- `first_windows_for`: half of the socket's receive buffer, at least one initial window. -/
def firstWindowsFor (rcv : Nat) : Nat := max (rcv / 2) initialCwnd

/-- `first_fits`: one more initial window fits; with nothing reserved it always does. -/
def fits (cap used : Nat) : Bool := used == 0 || decide (used + initialCwnd ≤ cap)

/-- `first_arrived`: the reservation less the bytes that arrived, given back whole below the smallest datagram. -/
def arrived (res len : Nat) : Nat := if res - len < minMss then 0 else res - len

/-- `first_wake`: the answers waiting (`n` of them) go, oldest first, while one more window fits. The reserved bytes
    after, and how many went. -/
def wake (cap : Nat) : Nat → Nat → Nat × Nat
  | used, 0 => (used, 0)
  | used, n + 1 =>
    if fits cap used then
      let r := wake cap (used + initialCwnd) n
      (r.1, r.2 + 1)
    else (used, 0)

/-- The unvalidated answers' share: half the budget, at least one window. -/
def half (cap : Nat) : Nat := max (cap / 2) initialCwnd

/-- `first_fits` for an unvalidated answer: one more window fits the budget and the unvalidated half (`uu` of it
    held); with none of the half held it always fits the half. -/
def fitsU (cap used uu : Nat) : Bool := fits cap used && (uu == 0 || decide (uu + initialCwnd ≤ half cap))

/-- `first_free_for`: an answer goes at once when it fits and no answer it must not overtake waits (`qv`, `qu`: the
    validated and unvalidated lists are empty). -/
def freeFor (val qv qu : Bool) (cap used uu : Nat) : Bool :=
  if val then qv && fits cap used else qv && qu && fitsU cap used uu

theorem cap_ge_window (b : Nat) (h : b ≠ 0) : initialCwnd ≤ firstCap b := by
  unfold firstCap; simp only [h, ite_false]; exact Nat.le_max_right _ _

theorem alone_fits (cap : Nat) : fits cap 0 = true := by
  simp [fits]

/-- An answer that fits keeps the reserved bytes within the budget, the first one included. -/
theorem reserve_bound (b used : Nat) (hb : b ≠ 0) (hu : used ≤ firstCap b) (hf : fits (firstCap b) used = true) :
    used + initialCwnd ≤ firstCap b := by
  have hw := cap_ge_window b hb
  unfold fits at hf
  by_cases h0 : used = 0
  · subst h0; omega
  · simp [h0] at hf; omega

/-- The bytes that arrive only shrink a reservation. -/
theorem arrived_le (res len : Nat) : arrived res len ≤ res := by
  unfold arrived; split <;> omega

/-- Waking keeps the reserved bytes within the budget, and stops only when the list is done or no window fits. -/
theorem wake_bound (b : Nat) (hb : b ≠ 0) : ∀ n used, used ≤ firstCap b → (wake (firstCap b) used n).1 ≤ firstCap b := by
  intro n
  induction n with
  | zero => intro used hu; simpa [wake] using hu
  | succ k ih =>
    intro used hu
    unfold wake
    split
    · exact ih _ (reserve_bound b used hb hu (by assumption))
    · exact hu

theorem wake_stops (cap : Nat) : ∀ n used, (wake cap used n).2 < n + 1 →
    (wake cap used n).2 = n ∨ fits cap (wake cap used n).1 = false := by
  intro n
  induction n with
  | zero => intro used _; left; simp [wake]
  | succ k ih =>
    intro used h
    unfold wake at h ⊢
    split
    · next hf =>
      rcases ih (used + initialCwnd) (by simp [hf] at h ⊢; omega) with h1 | h1
      · left; simp [h1]
      · right; exact h1
    · next hf => right; simpa using hf

/-- With nothing reserved a waiting answer always goes: a list is never left waiting on an empty budget. -/
theorem wake_from_empty (cap n : Nat) : (wake cap 0 (n + 1)).2 ≥ 1 := by
  simp [wake, alone_fits]

theorem half_ge_window (cap : Nat) : initialCwnd ≤ half cap := Nat.le_max_right _ _

/-- An unvalidated answer that fits keeps the unvalidated reservations within the half, the first one included. -/
theorem unval_bound (cap used uu : Nat) (hu : uu ≤ half cap) (hf : fitsU cap used uu = true) :
    uu + initialCwnd ≤ half cap := by
  have hw := half_ge_window cap
  unfold fitsU at hf
  by_cases h0 : uu = 0
  · subst h0; omega
  · simp [h0] at hf; omega

/-- An unvalidated answer never goes while a validated one waits. -/
theorem val_ahead (qu : Bool) (cap used uu : Nat) : freeFor false false qu cap used uu = false := by
  simp [freeFor]

/-- A validated answer waits only behind validated ones or for room in the whole budget, whatever the unvalidated
    ones hold or wait for. -/
theorem val_free (qu : Bool) (cap used uu : Nat) (h : fits cap used = true) : freeFor true true qu cap used uu = true := by
  simp [freeFor, h]

/-- Without the split the unvalidated answers pass the half: at the default budget a third window still fits. -/
theorem nosplit_breaks_half : fits (firstCap 176000) 88000 = true ∧ half (firstCap 176000) < 88000 + initialCwnd := by
  decide

theorem for_ge_window (rcv : Nat) : initialCwnd ≤ firstWindowsFor rcv := by
  unfold firstWindowsFor; exact Nat.le_max_right _ _

/-- Linux's stock receive buffer gives two windows' worth, and the default is four windows. -/
theorem stock_linux : firstWindowsFor 212992 = 106496 := by decide
theorem default_four : 4 * initialCwnd = 176000 := by decide

end Pinc.FirstWindows
