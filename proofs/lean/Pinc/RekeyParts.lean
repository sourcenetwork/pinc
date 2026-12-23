import Pinc.Axioms

/-!
# The halves of the key roll's messages

What `pinc-transport/src/conn/keys/bodies.rs` does with the halves of a REKEY message (`Bodies::take`).

The story. A request or an answer of a key roll is too long for the smallest packet, so its public body is cut in two
and each half travels in a packet of its own, with the name of the message it belongs to. The network loses, repeats
and reorders the packets, and a sender that gave a message up sends another one. The receiver has room for one body,
and must act only on a body that is whole and that is one message: two halves of two messages put together would be a
body nobody sent.

* `Parts` is what the receiver knows: the message the halves belong to (`of`) and which halves came.
* `take` is `Bodies::take`: a half of another message begins anew; when both are there the message is whole and the
  next half begins anew.
* `Buf` is the room for the body, one place per half; `put` writes a half in its place. `St` puts the two together
  with the halves that came since the last whole message (`since`, which no code reads).

`arrive_whole` is the promise, for every order, loss and repetition of the halves of any messages: when the receiver
acts, the room holds the two halves of the message it acts on, and both came since it acted last. `halves_join` says
that two halves put side by side are the body that was cut.

The Lean counterpart of `proofs/tla/RekeyParts.tla`, for any number of messages and arrivals. `TraceKeyLayer.lean`
replays the real connections with `take`.
-/

namespace Pinc.RekeyParts

/-- What the receiver knows of the message that arrives. -/
structure Parts (M : Type) where
  of : M
  first : Bool
  second : Bool

/-- `Bodies::take`: a half of message `m` arrives, the second one or the first. The new state, and whether the message
is whole. -/
def take {M : Type} [DecidableEq M] (p : Option (Parts M)) (m : M) (second : Bool) : Option (Parts M) × Bool :=
  -- the halves already there that this one may join: only those of the same message
  let old : Parts M := match p with
    | some q => if q.of = m then q else ⟨m, false, false⟩
    | none => ⟨m, false, false⟩
  let now : Parts M := if second then { old with second := true } else { old with first := true }
  if now.first && now.second then (none, true) else (some now, false)

/-- A body is cut in the middle, and the two halves side by side are the body. -/
theorem halves_join (n : Nat) (body : List Nat) : body.take n ++ body.drop n = body := List.take_append_drop n body

/-- The room for a body: what was written last in the place of each half (`none`: nothing yet). -/
structure Buf (B : Type) where
  first : Option B
  second : Option B

/-- A half goes to its own place. -/
def Buf.put {B : Type} (b : Buf B) (second : Bool) (h : B) : Buf B :=
  if second then { b with second := some h } else { b with first := some h }

/-- The receiver: what it knows, the room, and the halves that came since it acted last (never read). -/
structure St (M B : Type) where
  parts : Option (Parts M)
  buf : Buf B
  since : List (M × Bool)

/-- A half of message `m` arrives; `half m second` are its bytes. -/
def arrive {M B : Type} [DecidableEq M] (half : M → Bool → B) (s : St M B) (m : M) (second : Bool) : St M B × Bool :=
  let t := take s.parts m second
  (⟨t.1, s.buf.put second (half m second), if t.2 then [] else (m, second) :: s.since⟩, t.2)

/-- What holds between arrivals: a half counted as there is in its place, and it came since the receiver acted. -/
def Ok {M B : Type} (half : M → Bool → B) (s : St M B) : Prop :=
  ∀ q, s.parts = some q →
    (q.first = true → s.buf.first = some (half q.of false) ∧ (q.of, false) ∈ s.since) ∧
    (q.second = true → s.buf.second = some (half q.of true) ∧ (q.of, true) ∈ s.since) ∧
    ¬ (q.first = true ∧ q.second = true)

/-- Nothing arrived yet. -/
def St.init {M B : Type} (b : Buf B) : St M B := ⟨none, b, []⟩

theorem ok_init {M B : Type} (half : M → Bool → B) (b : Buf B) : Ok half (St.init (M := M) b) := by
  intro q h; cases h

/-- Every arrival keeps what holds. -/
theorem ok_arrive {M B : Type} [DecidableEq M] (half : M → Bool → B) (s : St M B) (h : Ok half s) (m : M)
    (second : Bool) : Ok half (arrive half s m second).1 := by
  intro q hq
  unfold arrive take at hq ⊢
  cases hp : s.parts with
  | none => cases second <;> simp_all [Buf.put] <;> subst hq <;> simp
  | some p =>
    obtain ⟨a, b, c⟩ := h p hp
    obtain ⟨o, f, g⟩ := p
    by_cases ho : o = m
    · subst ho
      cases second <;> cases f <;> cases g <;> simp_all [Buf.put] <;> subst hq <;> simp_all
    · cases second <;> simp_all [Buf.put] <;> subst hq <;> simp

/-- The promise: when an arrival makes a message whole, the room holds the two halves of that message, the other half
came since the receiver acted last, and the next message begins anew. -/
theorem arrive_whole {M B : Type} [DecidableEq M] (half : M → Bool → B) (s : St M B) (h : Ok half s) (m : M)
    (second : Bool) (hw : (arrive half s m second).2 = true) :
    (arrive half s m second).1.buf = ⟨some (half m false), some (half m true)⟩ ∧ (m, !second) ∈ s.since ∧
      (arrive half s m second).1.parts = none := by
  unfold arrive take at hw ⊢
  cases hp : s.parts with
  | none => cases second <;> simp_all
  | some p =>
    obtain ⟨a, b, c⟩ := h p hp
    obtain ⟨o, f, g⟩ := p
    by_cases ho : o = m
    · subst ho
      cases second <;> cases f <;> cases g <;> simp_all [Buf.put]
    · cases second <;> simp_all

/-- Any run of arrivals. -/
def run {M B : Type} [DecidableEq M] (half : M → Bool → B) (s : St M B) : List (M × Bool) → St M B
  | [] => s
  | (m, second) :: rest => run half (arrive half s m second).1 rest

/-- ... so the promise holds after any run, whatever the network did: a message acted on is made of its own halves. -/
theorem never_mixed {M B : Type} [DecidableEq M] (half : M → Bool → B) (b : Buf B) (arrivals : List (M × Bool)) (m : M)
    (second : Bool) (hw : (arrive half (run half (St.init b) arrivals) m second).2 = true) :
    (arrive half (run half (St.init b) arrivals) m second).1.buf = ⟨some (half m false), some (half m true)⟩ := by
  have ok : ∀ (l : List (M × Bool)) (s : St M B), Ok half s → Ok half (run half s l) := by
    intro l
    induction l with
    | nil => intro s h; exact h
    | cons x l ih => intro s h; obtain ⟨m', s'⟩ := x; exact ih _ (ok_arrive half s h m' s')
  exact (arrive_whole half _ (ok arrivals _ (ok_init half b)) m second hw).1

/-- The two halves of a message one after the other, in either order, make it whole, whatever came before: a lost half
sent again is enough. -/
theorem both_make_whole {M : Type} [DecidableEq M] (p : Option (Parts M)) (m : M) (second : Bool)
    (h : (take p m second).2 = false) : (take (take p m second).1 m (!second)).2 = true := by
  unfold take at h ⊢
  cases p with
  | none => cases second <;> simp
  | some q =>
    obtain ⟨o, f, g⟩ := q
    by_cases ho : o = m
    · subst ho; cases second <;> cases f <;> cases g <;> simp_all
    · cases second <;> simp [ho]

#audit_axioms Pinc.RekeyParts.halves_join
#audit_axioms Pinc.RekeyParts.ok_arrive
#audit_axioms Pinc.RekeyParts.arrive_whole
#audit_axioms Pinc.RekeyParts.never_mixed
#audit_axioms Pinc.RekeyParts.both_make_whole

end Pinc.RekeyParts
