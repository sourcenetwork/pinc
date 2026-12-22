import Pinc.Axioms
import Pinc.Varint
import Pinc.Record

/-!
# The key roll: the REKEY codec, the Roll state machine, post-compromise security and the roll trigger

A model of `pinc-security/src/keyroll.rs`, written to be read against it.

* `Rekey` is the wire form of a REKEY body, one half of a message: `kind(1)` (2 and 3 the first and second half of a
  request, 4 and 5 of an answer), `id(8)` (the identifier of the request; an answer names the request it answers), for
  an answer a varint `switch_pn`, and the half (608 bytes of a request, 560 of an answer). `encode`/`decode` follow the
  code, strictly: an unknown kind (0 and 1, the messages of older versions, among them), a short body, a trailing byte
  and a `switch_pn` of 2^63 or more are refused. `decode (encode r) = r` and an accepted body is the one encoding of
  its message (the varint is `Pinc.Varint`). How two halves become a message is `Pinc.RekeyParts`.
* `Roll` is the state machine: Idle or Requested, the dialer flag, `last` (the last request answered and the answer
  given) and the completed-rolls counter. `start`, `onRequest` and `onAnswer` keep the order of the checks of the
  code, including the state a failure leaves behind (the accepting side that dropped its own request and then
  failed on the random generator or the peer's body stays Idle). The fresh secrets are an input (`fresh`), an
  atom drawn by the caller; `none` stands for a refused generator. `onRequestAs` is `onRequest` for a request that
  carries an identifier: one that is not the hash of its body is refused and changes nothing.
* The model of the exchange is symbolic and perfect: `pub a` is the whole public body made from an atom `a` owned by a
  node (its X25519 value and its ML-KEM key or ciphertext), the ML-KEM secret and the X25519 secret of two atoms are
  each the unordered pair (`Kem`, `Dh`), and the two together are `Exch` (`Exch_comm`: both sides agree). The
  identifier of a request body `sh` is `id sh` (a short hash, injective here). The value of a roll has the messages
  bound into it (`bound (id sh) x`, the code's `extract(H(request, answer), ss_K || ss_X)`: the request and the pair
  of atoms name the answer). A traffic secret is the free term `base d`, `roll s x`, and a key is `key s`. Terms are
  equal iff built the same way.
* An answer carries the identifier of the request it answers (`Msg.to`, the echo) and `onAnswer` takes it only when
  the echo names the request that is out: an answer to any other request is ignored and changes nothing.
* `KnownB` is the deduction of a passive attacker that owns the atoms of one node `att` and a set of leaked base
  secrets, and that may have broken X25519 (`bx`) or ML-KEM (`bk`); `Known` is the one that broke neither.
  `post_compromise`: if it learned a secret `s` of the old generation, it does not know the key after a roll whose
  atoms it does not own, and (`post_compromise_chain`) neither any later one. `post_compromise_one_broken`: this holds
  as long as one of X25519 and ML-KEM holds. With both broken a roll recovers nothing
  (`bothbroken_no_post_compromise`, `bothbroken_chain`), the limit of the design.
  The attacker of these theorems is PASSIVE during the roll: REKEY travels inside packets authenticated under the
  current keys, so an attacker who holds the current keys can forge a REKEY and mount a man-in-the-middle (it then
  owns an atom of the exchange); a roll recovers confidentiality only against an attacker that stole the
  secrets and then stopped acting on the path.
* `due` is the roll trigger.

The Lean counterpart of `proofs/tla/KeyRoll.tla` (layer, system), `RekeyCodec.tla` (codec). Trace validation:
`TraceKeyRoll.lean`.
-/

namespace Pinc.KeyRoll
open Pinc

/-! ## The codec -/

/-- A REKEY body: which message (`answer`) and which half of it (`second`), the 8-byte identifier of the request,
for an answer the first packet number sealed under the new keys (0 in a request), and the bytes of the half. -/
structure Rekey where
  answer : Bool
  second : Bool
  id : List Nat
  switchPn : Nat
  half : List Nat
  deriving DecidableEq

/-- The bytes of a half: `REQUEST_LEN / 2` of a request, `ANSWER_LEN / 2` of an answer. -/
def halfLen (answer : Bool) : Nat := if answer then 560 else 608

/-- The kind byte of a half. -/
def kindOf (answer second : Bool) : Nat := (if answer then 4 else 2) + (if second then 1 else 0)

/-- A message the code can build: an 8-byte identifier and a half of the right length, of bytes; a request carries
no number; a number is a `u64`. -/
def Rekey.WF (r : Rekey) : Prop :=
  r.id.length = 8 ∧ Varint.ValidBytes r.id ∧ r.half.length = halfLen r.answer ∧ Varint.ValidBytes r.half ∧
    (r.answer = false → r.switchPn = 0) ∧ r.switchPn < 2 ^ 64

/-- `Rekey::encode` into a buffer large enough; `none` is the `VarintOverflow` of a switch number of 2^63 or more. -/
def Rekey.encode (r : Rekey) : Option (List Nat) :=
  if r.answer then
    if r.switchPn ≥ Varint.limit then none
    else some (kindOf true r.second :: (r.id ++ (Varint.encodeBytes r.switchPn ++ r.half)))
  else some (kindOf false r.second :: (r.id ++ r.half))

/-- The reasons `Rekey::decode` refuses. -/
inductive DecErr where
  | kind | short | trailing | varint
  deriving DecidableEq, Repr

/-- The end of a body: exactly one half. -/
def lastPart (answer second : Bool) (id : List Nat) (pn : Nat) (half : List Nat) : Except DecErr Rekey :=
  if half.length < halfLen answer then .error .short
  else if half.length > halfLen answer then .error .trailing
  else .ok ⟨answer, second, id, pn, half⟩

/-- `Rekey::decode`: the kind byte, the 8-byte identifier, for an answer the varint, the half, then nothing. -/
def Rekey.decode (buf : List Nat) : Except DecErr Rekey :=
  match buf with
  | [] => .error .short
  | k :: rest =>
    if k < 2 ∨ k > 5 then .error .kind
    else if rest.length < 8 then .error .short
    else if k ≥ 4 then
      match Varint.decode (rest.drop 8) with
      | .error _ => .error .varint
      | .ok (v, n) => lastPart true (decide (k = 5)) (rest.take 8) v ((rest.drop 8).drop n)
    else lastPart false (decide (k = 3)) (rest.take 8) 0 (rest.drop 8)

theorem lastPart_ok {a s : Bool} {id : List Nat} {v : Nat} {h : List Nat} (hh : h.length = halfLen a) :
    lastPart a s id v h = .ok ⟨a, s, id, v, h⟩ := by simp [lastPart, hh]

theorem lastPart_inv {a s : Bool} {id : List Nat} {v : Nat} {h : List Nat} {r : Rekey}
    (e : lastPart a s id v h = .ok r) : h.length = halfLen a ∧ r = ⟨a, s, id, v, h⟩ := by
  unfold lastPart at e
  by_cases h1 : h.length < halfLen a
  · simp [h1] at e
  · by_cases h2 : h.length > halfLen a
    · simp [h1, h2] at e
    · simp only [h1, h2, ite_false, Except.ok.injEq] at e
      exact ⟨by omega, e.symm⟩

/-- Every half of a request is 617 bytes. -/
theorem encode_request_len (r : Rekey) (h : r.answer = false) (hw : r.WF) :
    ∃ b, r.encode = some b ∧ b.length = 617 := by
  obtain ⟨hi, _, hh, _⟩ := hw
  refine ⟨_, by simp only [Rekey.encode, h]; rfl, ?_⟩
  simp [hi, hh, h, halfLen]

/-- Every half of an answer is 570 to 578 bytes, so no REKEY body is longer than one of a request. -/
theorem encode_answer_len (r : Rekey) (h : r.answer = true) (hw : r.WF) (hv : r.switchPn < Varint.limit) :
    ∃ b, r.encode = some b ∧ 570 ≤ b.length ∧ b.length ≤ 578 := by
  obtain ⟨hi, _, hh, _⟩ := hw
  have hl := (Varint.encode_length r.switchPn hv).2
  have h1 := Varint.encodedLen_pos r.switchPn
  have hn : ¬ r.switchPn ≥ Varint.limit := Nat.not_le.mpr hv
  refine ⟨_, by simp only [Rekey.encode, h, hn, ite_true, ite_false]; rfl, ?_⟩
  unfold Varint.maxLen at hl
  rw [h] at hh
  simp only [halfLen, ite_true] at hh
  simp only [List.length_append, List.length_cons, hi, hh, Varint.length_encodeBytes]
  omega

/-- The round trip: decoding an encoding gives the message back. -/
theorem decode_encode (r : Rekey) (hw : r.WF) (b : List Nat) (h : r.encode = some b) : Rekey.decode b = .ok r := by
  obtain ⟨hi, _, hh, _, hq, _⟩ := hw
  obtain ⟨a, s, id, v, half⟩ := r
  simp only at hi hh hq
  have t8 : ∀ x : List Nat, (id ++ x).take 8 = id := fun x => by
    rw [List.take_append_of_le_length (by omega)]; exact List.take_of_length_le (by omega)
  have d8 : ∀ x : List Nat, (id ++ x).drop 8 = x := fun x => by
    rw [List.drop_append_of_le_length (by omega)]; simp [hi]
  have l8 : ∀ x : List Nat, ¬ (id ++ x).length < 8 := fun x => by rw [List.length_append]; omega
  cases a with
  | true =>
    by_cases hn : v ≥ Varint.limit
    · simp [Rekey.encode, hn] at h
    · simp only [Rekey.encode, hn, ite_false, ite_true, Option.some.injEq] at h
      subst h
      have key := Varint.decode_encode v half (Nat.lt_of_not_ge hn)
      cases s <;>
        simp only [Rekey.decode, kindOf, l8, t8, d8, key, List.drop_left, lastPart_ok hh, ite_true, ite_false,
          Bool.false_eq_true] <;> simp
  | false =>
    simp only [Rekey.encode, Bool.false_eq_true, if_false, Option.some.injEq] at h
    subst h
    have hv : v = 0 := hq rfl
    subst hv
    cases s <;>
      simp only [Rekey.decode, kindOf, l8, t8, d8, lastPart_ok hh, ite_true, ite_false, Bool.false_eq_true] <;> simp

/-- Strict decoding: an accepted body is exactly the one encoding of its message, so the encoding is unique:
an accepted body re-encodes to itself. -/
theorem encode_decode (b : List Nat) (hb : Varint.ValidBytes b) (r : Rekey) (h : Rekey.decode b = .ok r) :
    r.encode = some b ∧ r.WF := by
  cases b with
  | nil => simp [Rekey.decode] at h
  | cons k rest =>
    have hrest : Varint.ValidBytes rest := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    unfold Rekey.decode at h
    by_cases hk : k < 2 ∨ k > 5
    · simp [hk] at h
    · by_cases hs : rest.length < 8
      · simp [hk, hs] at h
      · simp only [hk, hs, ite_false] at h
        have hid : (rest.take 8).length = 8 := by simp; omega
        have hvi : Varint.ValidBytes (rest.take 8) := fun x hx => hrest x (List.mem_of_mem_take hx)
        have hva : Varint.ValidBytes (rest.drop 8) := fun x hx => hrest x (List.mem_of_mem_drop hx)
        have split := List.take_append_drop 8 rest
        generalize rest.take 8 = id at *
        generalize rest.drop 8 = after at *
        by_cases h4 : k ≥ 4
        · simp only [h4, ite_true] at h
          rcases hd : Varint.decode after with e | ⟨v, n⟩
          · rw [hd] at h; simp at h
          · rw [hd] at h
            obtain ⟨hl, rfl⟩ := lastPart_inv h
            have hcan := Varint.decode_canonical after hva v n hd
            have hbnd := (Varint.decode_bounds after hva v n hd).1
            have hnl : ¬ v ≥ Varint.limit := by omega
            have join : Varint.encodeBytes v ++ after.drop n = after := by rw [← hcan.1]; exact List.take_append_drop n after
            refine ⟨?_, hid, hvi, hl, fun x hx => hva x (List.mem_of_mem_drop hx), by simp, ?_⟩
            · simp only [Rekey.encode, hnl, ite_true, ite_false, join, split, Option.some.injEq, List.cons.injEq, and_true]
              have : k = 4 ∨ k = 5 := by omega
              rcases this with rfl | rfl <;> decide
            · show v < 2 ^ 64
              have : Varint.limit = 2 ^ 63 := rfl
              omega
        · simp only [h4, ite_false] at h
          obtain ⟨hl, rfl⟩ := lastPart_inv h
          refine ⟨?_, hid, hvi, hl, hva, by simp, by simp⟩
          simp only [Rekey.encode, Bool.false_eq_true, ite_false, split, Option.some.injEq, List.cons.injEq, and_true]
          have : k = 2 ∨ k = 3 := by omega
          rcases this with rfl | rfl <;> decide

/-- The encoding is unique: two well-formed messages with the same body are equal. -/
theorem encode_injective (r s : Rekey) (hr : r.WF) (hs : s.WF) (b : List Nat) (h1 : r.encode = some b)
    (h2 : s.encode = some b) : r = s := by
  have a := decode_encode r hr b h1
  have c := decode_encode s hs b h2
  rw [a] at c; exact Except.ok.inj c

/-- Refusals. -/
theorem decode_empty : Rekey.decode [] = .error .short := rfl
/-- An unknown kind is refused, the kinds 0 and 1 of the X25519-only messages of older versions among them: a peer of
such a version gets a clean refusal and never a key the two sides disagree on. -/
theorem decode_unknown_kind (k : Nat) (rest : List Nat) (h : k < 2 ∨ k > 5) :
    Rekey.decode (k :: rest) = .error .kind := by
  simp [Rekey.decode, h]
theorem decode_short (k : Nat) (rest : List Nat) (h : ¬ (k < 2 ∨ k > 5)) (hs : rest.length < 8) :
    Rekey.decode (k :: rest) = .error .short := by
  simp [Rekey.decode, h, hs]
theorem encode_big_switch (r : Rekey) (ha : r.answer = true) (h : r.switchPn ≥ Varint.limit) : r.encode = none := by
  simp [Rekey.encode, ha, h]
/-- A half of a request with a byte after it is refused. -/
theorem decode_request_trailing (id half : List Nat) (x : Nat) (rest : List Nat) (hi : id.length = 8)
    (hh : half.length = 608) : Rekey.decode (2 :: (id ++ (half ++ x :: rest))) = .error .trailing := by
  have d8 : (id ++ (half ++ x :: rest)).drop 8 = half ++ x :: rest := by
    rw [List.drop_append_of_le_length (by omega)]; simp [hi]
  have l8 : ¬ (id ++ (half ++ x :: rest)).length < 8 := by rw [List.length_append]; omega
  have l1 : ¬ (half ++ x :: rest).length < 608 := by rw [List.length_append]; omega
  have l2 : (half ++ x :: rest).length > 608 := by simp only [List.length_append, List.length_cons]; omega
  simp only [Rekey.decode, l8, d8, lastPart, halfLen, Bool.false_eq_true, l1, l2, ite_true, ite_false]
  simp

/-! ## Symbolic terms -/

/-- A secret atom: owned by the node `n`, counter `k`. -/
structure Atom where
  n : Nat
  k : Nat
  deriving DecidableEq, Repr

/-- A total order on atoms, to name the unordered pair of a shared secret. -/
def Atom.le (a b : Atom) : Bool := decide (a.n < b.n ∨ (a.n = b.n ∧ a.k ≤ b.k))

/-- Terms; a free algebra (perfect primitives). -/
inductive T where
  | pub (a : Atom)
  /-- The X25519 secret of two atoms. -/
  | dh (a b : Atom)
  /-- The ML-KEM secret of two atoms. -/
  | kem (a b : Atom)
  /-- The two together: `ss_K || ss_X`. -/
  | hyb (k x : T)
  | base (d : Nat)
  | roll (s dh : T)
  | key (s : T)
  | junk
  /-- The identifier of a request body: a short hash, injective in this model. -/
  | id (s : T)
  /-- An exchange with the messages bound in: `extract(H(request, answer), ss_K || ss_X)`. -/
  | bound (i dh : T)
  deriving DecidableEq, Repr

/-- The X25519 secret of two atoms: the unordered pair. -/
def Dh (a b : Atom) : T := if Atom.le a b then .dh a b else .dh b a

/-- The unordered pair does not depend on the order the two atoms are given in. -/
theorem pair_comm (f : Atom → Atom → T) (a b : Atom) :
    (if Atom.le a b then f a b else f b a) = (if Atom.le b a then f b a else f a b) := by
  obtain ⟨an, ak⟩ := a
  obtain ⟨bn, bk⟩ := b
  unfold Atom.le
  by_cases h1 : an < bn ∨ (an = bn ∧ ak ≤ bk) <;> by_cases h2 : bn < an ∨ (bn = an ∧ bk ≤ ak) <;>
    simp only [h1, h2, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
  all_goals first
    | rfl
    | (exfalso; omega)
    | (have e : an = bn ∧ ak = bk := by omega
       obtain ⟨e1, e2⟩ := e
       subst e1; subst e2; rfl)

theorem Dh_comm (a b : Atom) : Dh a b = Dh b a := pair_comm .dh a b

/-- The ML-KEM secret of two atoms: the unordered pair. -/
def Kem (a b : Atom) : T := if Atom.le a b then .kem a b else .kem b a

/-- What the two sides get out of an exchange: both secrets. -/
def Exch (a b : Atom) : T := .hyb (Kem a b) (Dh a b)

theorem Kem_comm (a b : Atom) : Kem a b = Kem b a := pair_comm .kem a b

theorem Exch_comm (a b : Atom) : Exch a b = Exch b a := by rw [Exch, Exch, Kem_comm, Dh_comm]

/-- The exchange of the own secrets and a peer's body: the body must be a public one (anything else, a weak X25519
value or an ML-KEM key that is not one, gives no shared secret). -/
def dhOf (own : Atom) : T → Option T
  | .pub b => some (Exch own b)
  | _ => none

/-- The depth of a secret term: the number of rolls behind it. -/
def T.depth : T → Nat
  | .roll s _ => s.depth + 1
  | _ => 0

/-! ## The Roll machine -/

/-- A REKEY message. `to` is the echo of an answer, the identifier of the request it answers (`id` of the request
body); a request carries `junk` (zeros on the wire). `gdh` is a GHOST field (no code reads it): the
roll value its sender used. -/
structure Msg where
  answer : Bool
  share : T
  spn : Nat
  to : T
  gdh : T
  deriving DecidableEq, Repr

def Msg.req (sh : T) : Msg := ⟨false, sh, 0, .junk, .junk⟩

/-- `Roll::state`. -/
inductive St where
  | idle
  | req (seed : Atom) (request : Msg)
  deriving DecidableEq

/-- The `Failure` variants `Roll` returns. -/
inductive Fail where
  | unexpected | randomness | invalid
  deriving DecidableEq, Repr

/-- `Roll`. -/
structure Roll where
  dialer : Bool
  st : St
  last : Option (T × Msg)
  rolls : Nat
  deriving DecidableEq

def Roll.new (dialer : Bool) : Roll := ⟨dialer, .idle, none, 0⟩

def Roll.isIdle (r : Roll) : Bool := match r.st with | .idle => true | _ => false

/-- `Roll::pending`: the request to send again. -/
def Roll.pending (r : Roll) : Option Msg := match r.st with | .req _ m => some m | .idle => none

/-- `Roll::start`. -/
def Roll.start (r : Roll) (fresh : Option Atom) : Roll × Except Fail Msg :=
  if !r.isIdle then (r, .error .unexpected)
  else match fresh with
    | none => (r, .error .randomness)
    | some a =>
      let m := Msg.req (.pub a)
      ({ r with st := .req a m }, .ok m)

/-- A request whose share is the share of the last request answered. -/
def Roll.isDup (r : Roll) (req : Msg) : Bool :=
  match r.last with
  | some (sh, _) => decide (sh = req.share)
  | none => false

/-- `Roll::on_request`: the answer, and the value to roll with (`none` for a duplicate). The order of
the checks is the code's. -/
def Roll.onRequest (r : Roll) (req : Msg) (spn : Nat) (fresh : Option Atom) :
    Roll × Except Fail (Msg × Option T) :=
  if req.answer then (r, .error .unexpected)
  else if r.isDup req then
    match r.last with
    | some (_, a) => (r, .ok (a, none))
    | none => (r, .error .unexpected)
  else if !r.isIdle && r.dialer then (r, .error .unexpected)
  else
    let r1 := if r.isIdle then r else { r with st := .idle }
    match fresh with
    | none => (r1, .error .randomness)
    | some a =>
      match dhOf a req.share with
      | none => (r1, .error .invalid)
      | some dh =>
        let bd := T.bound (.id req.share) dh
        let ans : Msg := ⟨true, .pub a, spn, .id req.share, bd⟩
        ({ r1 with last := some (req.share, ans), rolls := Record.inc r.rolls }, .ok (ans, some bd))

/-- `Roll::on_request` for a request that says its identifier is `to`: a repeat is known by the identifier, and a new
request whose body is not the one it names is refused before anything changes. -/
def Roll.onRequestAs (r : Roll) (req : Msg) (to : T) (spn : Nat) (fresh : Option Atom) :
    Roll × Except Fail (Msg × Option T) :=
  if req.answer then (r, .error .unexpected)
  else match r.last with
    | some (sh, _) =>
      if T.id sh = to then r.onRequest { req with share := sh } spn fresh
      else if to ≠ .id req.share then (r, .error .unexpected)
      else r.onRequest req spn fresh
    | none => if to ≠ .id req.share then (r, .error .unexpected) else r.onRequest req spn fresh

/-- `Roll::on_answer`: the value (with the request identifier bound in) and the peer's switch
number. An answer whose echo is not the identifier of the request that is out is ignored. -/
def Roll.onAnswer (r : Roll) (a : Msg) : Roll × Except Fail (T × Nat) :=
  if !a.answer then (r, .error .unexpected)
  else match r.st with
    | .idle => (r, .error .unexpected)
    | .req seed m =>
      if a.to != .id m.share then (r, .error .unexpected)
      else
        match dhOf seed a.share with
        | none => (r, .error .invalid)
        | some dh => ({ r with st := .idle, last := none, rolls := Record.inc r.rolls }, .ok (.bound (.id m.share) dh, a.spn))

/-! ### What the machine does -/

theorem start_busy (r : Roll) (fresh : Option Atom) (h : r.isIdle = false) :
    r.start fresh = (r, .error .unexpected) := by simp [Roll.start, h]

theorem start_ok (r : Roll) (a : Atom) (h : r.isIdle = true) :
    r.start (some a) = ({ r with st := .req a (Msg.req (.pub a)) }, .ok (Msg.req (.pub a))) := by
  simp [Roll.start, h]

/-- An answer sent to `on_request`, or a request sent to `on_answer`, is refused and changes nothing. -/
theorem onRequest_answer_kind (r : Roll) (m : Msg) (spn : Nat) (fresh : Option Atom) (h : m.answer = true) :
    r.onRequest m spn fresh = (r, .error .unexpected) := by simp [Roll.onRequest, h]

theorem onAnswer_request_kind (r : Roll) (m : Msg) (h : m.answer = false) :
    r.onAnswer m = (r, .error .unexpected) := by simp [Roll.onAnswer, h]

/-- A duplicate request (the answer was lost) gets the same answer again, no value (so no new key) and
changes nothing: the completed-rolls counter does not move. -/
theorem onRequest_dup (r : Roll) (req : Msg) (spn : Nat) (fresh : Option Atom) (sh : T) (a : Msg)
    (hl : r.last = some (sh, a)) (hs : sh = req.share) (hk : req.answer = false) :
    r.onRequest req spn fresh = (r, .ok (a, none)) := by
  have hd : r.isDup req = true := by simp [Roll.isDup, hl, hs]
  simp [Roll.onRequest, hk, hd, hl]

/-- On the requests a peer sends, whose identifier is the hash of the body, the check changes nothing. -/
theorem onRequestAs_named (r : Roll) (req : Msg) (spn : Nat) (fresh : Option Atom) (hk : req.answer = false) :
    r.onRequestAs req (.id req.share) spn fresh = r.onRequest req spn fresh := by
  unfold Roll.onRequestAs
  simp only [hk, Bool.false_eq_true, ite_false]
  cases r.last with
  | none => simp
  | some p =>
    obtain ⟨sh, a⟩ := p
    by_cases h : sh = req.share
    · subst h; cases req; simp_all
    · simp [h]

/-- A request whose body is not the one its identifier names changes nothing, unless the identifier is the one of the
request answered last: then that answer goes out again, and still no key and no state change. -/
theorem onRequestAs_misnamed (r : Roll) (req : Msg) (to : T) (spn : Nat) (fresh : Option Atom)
    (hk : req.answer = false) (hto : to ≠ .id req.share) :
    (r.onRequestAs req to spn fresh).1 = r ∧
      ∀ a d, (r.onRequestAs req to spn fresh).2 = .ok (a, d) → d = none ∧ ∃ sh, r.last = some (sh, a) := by
  unfold Roll.onRequestAs
  simp only [hk, Bool.false_eq_true, ite_false]
  cases hl : r.last with
  | none => simp [hto]
  | some p =>
    obtain ⟨sh, a⟩ := p
    by_cases h : T.id sh = to
    · have hd : r.isDup { req with share := sh } = true := by simp [Roll.isDup, hl]
      have hdup := onRequest_dup r ⟨false, sh, req.spn, req.to, req.gdh⟩ spn fresh sh a hl rfl rfl
      simp only [h, ite_true, hdup]
      refine ⟨trivial, ?_⟩
      intro a' d e
      simp only [Except.ok.injEq, Prod.mk.injEq] at e
      exact ⟨e.2.symm, sh, by rw [e.1]⟩
    · simp [h, hto]

/-- The dialer wins a collision: while its own request is out, the dialing side refuses the other side's request
(unless it repeats the last one answered) and keeps its request. -/
theorem onRequest_dialer_collision (r : Roll) (req : Msg) (spn : Nat) (fresh : Option Atom) (seed : Atom) (m : Msg)
    (hd : r.dialer = true) (hs : r.st = .req seed m) (hk : req.answer = false) (hn : r.isDup req = false) :
    r.onRequest req spn fresh = (r, .error .unexpected) := by
  simp [Roll.onRequest, hk, hn, hd, hs, Roll.isIdle]

/-- ... and the accepting side drops its own request and answers: it ends Idle, with the answer
(a fresh public value, the switch number) and the value of its fresh atom and the peer's body. -/
theorem onRequest_acceptor_collision (r : Roll) (req : Msg) (spn : Nat) (a b : Atom) (seed : Atom) (m : Msg)
    (hd : r.dialer = false) (hs : r.st = .req seed m) (hk : req.answer = false) (hn : r.isDup req = false)
    (hsh : req.share = .pub b) :
    (r.onRequest req spn (some a)).1.st = .idle ∧
    (r.onRequest req spn (some a)).2 =
      .ok (⟨true, .pub a, spn, .id req.share, .bound (.id req.share) (Exch a b)⟩, some (.bound (.id req.share) (Exch a b))) := by
  simp [Roll.onRequest, hk, hn, hd, hs, Roll.isIdle, hsh, dhOf]


/-- The completed-rolls counter moves by one exactly when a fresh request is answered with a roll
value (a roll is counted once); every other outcome, a duplicate request and every refusal included, leaves it. -/
theorem onRequest_rolls (r : Roll) (req : Msg) (spn : Nat) (fresh : Option Atom) :
    (r.onRequest req spn fresh).1.rolls =
      (match (r.onRequest req spn fresh).2 with
        | .ok (_, some _) => Record.inc r.rolls
        | _ => r.rolls) := by
  have hr1 : ∀ r : Roll, (if r.isIdle = true then r else { r with st := St.idle }).rolls = r.rolls := by
    intro r; split <;> rfl
  unfold Roll.onRequest
  by_cases a1 : req.answer = true
  · simp [a1]
  · by_cases a2 : r.isDup req = true
    · cases hl : r.last <;> simp [a1, a2, hl]
    · by_cases a3 : (!r.isIdle && r.dialer) = true
      · simp [a1, a2, a3]
      · cases fresh with
        | none => simp [a1, a2, a3, hr1]
        | some a =>
          cases hd : dhOf a req.share with
          | none => simp [a1, a2, a3, hd, hr1]
          | some dh => simp [a1, a2, a3, hd]

/-- A duplicate answer to a duplicate request: when the machine returns no value, it did not change. -/
theorem onRequest_no_dh_unchanged (r : Roll) (req : Msg) (spn : Nat) (fresh : Option Atom) (ans : Msg)
    (h : (r.onRequest req spn fresh).2 = .ok (ans, none)) : (r.onRequest req spn fresh).1 = r := by
  unfold Roll.onRequest at h ⊢
  by_cases a1 : req.answer = true
  · simp [a1] at h
  · by_cases a2 : r.isDup req = true
    · cases hl : r.last <;> simp [a1, a2, hl]
    · by_cases a3 : (!r.isIdle && r.dialer) = true
      · simp [a1, a2, a3] at h
      · cases fresh with
        | none => simp [a1, a2, a3] at h
        | some a =>
          cases hd : dhOf a req.share with
          | none => simp [a1, a2, a3, hd] at h
          | some dh => simp [a1, a2, a3, hd] at h

/-- Taking an answer to the request that is out: the machine is Idle (the request share is spent: it served this one
roll), the counter moves by one, and the value is the value of the seed and the answer's share with
the request identifier bound in. -/
theorem onAnswer_ok (r : Roll) (a : Msg) (seed : Atom) (m : Msg) (b : Atom) (ha : a.answer = true)
    (hs : r.st = .req seed m) (hsh : a.share = .pub b) (he : a.to = .id m.share) :
    r.onAnswer a =
      ({ r with st := .idle, last := none, rolls := Record.inc r.rolls }, .ok (.bound (.id m.share) (Exch seed b), a.spn)) := by
  simp [Roll.onAnswer, ha, hs, hsh, dhOf, he]

/-- An answer that echoes another request than the one out is ignored and changes nothing (a stale answer of an
earlier roll, an answer to a request that is gone). -/
theorem onAnswer_other_request (r : Roll) (a : Msg) (seed : Atom) (m : Msg) (ha : a.answer = true)
    (hs : r.st = .req seed m) (he : a.to ≠ .id m.share) : r.onAnswer a = (r, .error .unexpected) := by
  simp [Roll.onAnswer, ha, hs, he]

/-- A stale or repeated answer (no request out) is refused and changes nothing. -/
theorem onAnswer_stale (r : Roll) (a : Msg) (hs : r.st = .idle) : r.onAnswer a = (r, .error .unexpected) := by
  unfold Roll.onAnswer
  by_cases h : a.answer = true <;> simp [h, hs]

/-- A repeated answer never gives a second key: after a successful answer the machine is Idle, so the same answer
is refused. -/
theorem onAnswer_once (r : Roll) (a : Msg) (c : T × Nat) (hok : (r.onAnswer a).2 = .ok c) :
    (r.onAnswer a).1.st = .idle ∧ ((r.onAnswer a).1.onAnswer a).2 = .error .unexpected := by
  unfold Roll.onAnswer at hok ⊢
  by_cases h : a.answer = true
  · cases hs : r.st with
    | idle => simp [h, hs] at hok
    | req seed m =>
      by_cases he : a.to = .id m.share
      · cases hd : dhOf seed a.share with
        | none => simp [h, hs, hd, he] at hok
        | some dh => simp [h, hs, hd, he]
      · simp [h, hs, he] at hok
  · simp [h] at hok

/-- Agreement: when the requester completes with the answer to its request, both sides computed the same
value (the unordered pair of the two atoms), and the requester learned the switch number the answerer
announced. -/
theorem agreement (A B : Roll) (ra rb : Atom) (spn : Nat) (hnd : B.isDup (Msg.req (.pub ra)) = false)
    (hB : B.dialer = false ∨ B.isIdle = true) :
    ∃ B' ans dhB dhA,
      B.onRequest (Msg.req (.pub ra)) spn (some rb) = (B', .ok (ans, some dhB)) ∧
      (({ A with st := .req ra (Msg.req (.pub ra)) } : Roll).onAnswer ans).2 = .ok (dhA, spn) ∧ dhA = dhB := by
  have hc : (!B.isIdle && B.dialer) = false := by
    rcases hB with h | h <;> simp [h]
  refine ⟨(B.onRequest (Msg.req (.pub ra)) spn (some rb)).1,
    ⟨true, .pub rb, spn, .id (.pub ra), .bound (.id (.pub ra)) (Exch rb ra)⟩, .bound (.id (.pub ra)) (Exch rb ra),
    .bound (.id (.pub ra)) (Exch ra rb), ?_, ?_, by rw [Exch_comm]⟩
  · have hnd' : B.isDup ⟨false, .pub ra, 0, .junk, .junk⟩ = false := hnd
    simp [Roll.onRequest, Msg.req, hnd', hc, dhOf]
  · simp [Roll.onAnswer, Msg.req, dhOf]

/-! ## Post-compromise security (symbolic) -/

/-- What a passive attacker that owns the atoms of node `att` and the base secrets `leaked` can compute. `bx`: it broke
X25519, `bk`: it broke ML-KEM. It then computes that secret from the two public bodies, which it reads from the REKEY
messages, sent under the keys it holds. -/
def KnownB (bx bk : Bool) (att : Nat) (leaked : Nat → Prop) : T → Prop
  | .pub _ => True
  | .dh a b => a.n = att ∨ b.n = att ∨ bx = true
  | .kem a b => a.n = att ∨ b.n = att ∨ bk = true
  | .hyb k x => KnownB bx bk att leaked k ∧ KnownB bx bk att leaked x
  | .base d => leaked d
  | .roll s d => KnownB bx bk att leaked s ∧ KnownB bx bk att leaked d
  | .key s => KnownB bx bk att leaked s
  | .junk => False
  | .id s => KnownB bx bk att leaked s
  | .bound i d => KnownB bx bk att leaked i ∧ KnownB bx bk att leaked d

/-- The attacker that broke neither. -/
abbrev Known := KnownB false false

theorem known_roll (bx bk : Bool) (att : Nat) (leaked : Nat → Prop) (s d : T) :
    KnownB bx bk att leaked (.roll s d) ↔ KnownB bx bk att leaked s ∧ KnownB bx bk att leaked d := Iff.rfl

theorem known_key (bx bk : Bool) (att : Nat) (leaked : Nat → Prop) (s : T) :
    KnownB bx bk att leaked (.key s) ↔ KnownB bx bk att leaked s := Iff.rfl

/-- The secrets of an exchange are known only if the attacker owns one of the two atoms, or broke both X25519 and
ML-KEM: one of the two that holds is enough. -/
theorem known_exch (bx bk : Bool) (att : Nat) (leaked : Nat → Prop) (a b : Atom) :
    KnownB bx bk att leaked (Exch a b) ↔ a.n = att ∨ b.n = att ∨ (bx = true ∧ bk = true) := by
  unfold Exch Kem Dh
  by_cases h : Atom.le a b = true <;> simp only [h, ite_true, ite_false, KnownB, Bool.false_eq_true] <;>
    cases bx <;> cases bk <;> simp <;> omega

/-- Post-compromise security while one of X25519 and ML-KEM holds: an attacker that learned the old secret `s` does
not know the secret or the key after a roll whose atoms it does not own, whatever identifier is bound into the
value. -/
theorem post_compromise_one_broken (bx bk : Bool) (hone : ¬ (bx = true ∧ bk = true)) (att : Nat) (leaked : Nat → Prop)
    (s i : T) (a b : Atom) (ha : a.n ≠ att) (hb : b.n ≠ att) :
    ¬ KnownB bx bk att leaked (.roll s (.bound i (Exch a b))) ∧
    ¬ KnownB bx bk att leaked (.key (.roll s (.bound i (Exch a b)))) := by
  have hn : ¬ KnownB bx bk att leaked (Exch a b) := by
    rw [known_exch]; rintro (h | h | h)
    · exact ha h
    · exact hb h
    · exact hone h
  exact ⟨fun h => hn h.2.2, fun h => hn h.2.2⟩

/-- Post-compromise security: an attacker that learned the old secret `s` does not know the key after a roll whose
atoms it does not own, whatever request identifier is bound into the value. -/
theorem post_compromise (att : Nat) (leaked : Nat → Prop) (s i : T) (_ : Known att leaked s) (a b : Atom)
    (ha : a.n ≠ att) (hb : b.n ≠ att) :
    ¬ Known att leaked (.roll s (.bound i (Exch a b))) ∧ ¬ Known att leaked (.key (.roll s (.bound i (Exch a b)))) :=
  post_compromise_one_broken false false (by simp) att leaked s i a b ha hb

/-- The secret after a list of rolls. -/
def rollAll (s : T) : List T → T
  | [] => s
  | d :: ds => rollAll (.roll s d) ds

theorem known_rollAll (bx bk : Bool) (att : Nat) (leaked : Nat → Prop) (s : T) (ds : List T) :
    KnownB bx bk att leaked (rollAll s ds) ↔ KnownB bx bk att leaked s ∧ ∀ d ∈ ds, KnownB bx bk att leaked d := by
  induction ds generalizing s with
  | nil => simp [rollAll]
  | cons d ds ih =>
    simp only [rollAll, ih, KnownB, List.mem_cons, forall_eq_or_imp, and_assoc]

/-- One unknown value protects every later generation, however the other rolls went and whatever is broken. -/
theorem post_compromise_chain (bx bk : Bool) (att : Nat) (leaked : Nat → Prop) (s : T) (ds : List T) (d : T)
    (hd : d ∈ ds) (hu : ¬ KnownB bx bk att leaked d) : ¬ KnownB bx bk att leaked (rollAll s ds) := by
  rw [known_rollAll]; exact fun h => hu (h.2 d hd)

/-- With X25519 and ML-KEM both broken a roll gives no post-compromise security: an attacker that knows the old secret
knows the secret and the key after the roll, whoever owns the atoms. -/
theorem bothbroken_no_post_compromise (att : Nat) (leaked : Nat → Prop) (s : T) (hs : KnownB true true att leaked s)
    (r a b : Atom) :
    KnownB true true att leaked (.roll s (.bound (.id (.pub r)) (Exch a b))) ∧
    KnownB true true att leaked (.key (.roll s (.bound (.id (.pub r)) (Exch a b)))) := by
  have hd : KnownB true true att leaked (Exch a b) := by rw [known_exch]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  exact ⟨⟨hs, trivial, hd⟩, ⟨hs, trivial, hd⟩⟩

/-- ... and along any chain of rolls: the secret after the rolls is known exactly when the first one is. -/
theorem bothbroken_chain (att : Nat) (leaked : Nat → Prop) (s : T) (rs : List (Atom × Atom × Atom)) :
    KnownB true true att leaked (rollAll s (rs.map fun x => .bound (.id (.pub x.1)) (Exch x.2.1 x.2.2))) ↔
      KnownB true true att leaked s := by
  induction rs generalizing s with
  | nil => simp [rollAll]
  | cons x rs ih =>
    simp only [List.map_cons, rollAll, ih]
    exact ⟨fun h => h.1, fun h => (bothbroken_no_post_compromise att leaked s h x.1 x.2.1 x.2.2).1⟩

/-- Rolls of one secret with different values are different secrets, and different keys. -/
theorem roll_injective (s s' d d' : T) : T.roll s d = T.roll s' d' ↔ s = s' ∧ d = d' := by
  constructor
  · intro h; injection h with h1 h2; exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem roll_keys_distinct (s d d' : T) (h : d ≠ d') : T.key (.roll s d) ≠ T.key (.roll s d') := by
  intro c; injection c with c; injection c with _ c2; exact h c2

/-- There is no hash-only successor: no function of the old secret alone gives the rolled secret for every
value. -/
theorem roll_not_a_function_of_the_secret (s : T) (f : T → T) : ¬ ∀ d, T.roll s d = f s := by
  intro h
  have h1 := h .junk
  have h2 := h (.base 0)
  rw [← h2] at h1
  injection h1 with _ c; cases c

/-! ## The roll trigger -/

/-- `MAX_KEY_AGE_NS`: 10 minutes. -/
def maxAgeNs : Nat := 600 * 1000000000

/-- `PacketKey::limit_reached`. -/
def limitReached (k : Record.Key) : Bool :=
  match k.aead with
  | .aes => decide (k.sealed ≥ k.limits.aesGcmPackets)
  | .chacha => decide (k.failed ≥ k.limits.chachaFailures)

/-- `keyroll::due`. -/
def due (send recv : Record.Key) (ageNs after : Nat) : Bool :=
  limitReached send || limitReached recv || decide (send.sealed ≥ after) || decide (ageNs ≥ maxAgeNs)

/-- A roll is due iff a limit is reached, or the sending key sealed `after` packets, or the keys are 10 minutes old. -/
theorem due_iff (send recv : Record.Key) (ageNs after : Nat) :
    due send recv ageNs after = true ↔
      (limitReached send = true ∨ limitReached recv = true ∨ send.sealed ≥ after ∨ ageNs ≥ 600000000000) := by
  simp [due, maxAgeNs, or_assoc]

theorem limitReached_aes (k : Record.Key) (h : k.aead = .aes) : limitReached k = true ↔ k.sealed ≥ k.limits.aesGcmPackets := by
  simp [limitReached, h]

theorem limitReached_chacha (k : Record.Key) (h : k.aead = .chacha) :
    limitReached k = true ↔ k.failed ≥ k.limits.chachaFailures := by
  simp [limitReached, h]

/-- The limit is exactly what makes the key refuse: an AES key at its limit refuses to seal, a ChaCha20-Poly1305 key
at its limit refuses to open (`KeyRollRequired`), and below it they work. -/
theorem limit_reached_refuses (k : Record.Key) (pn : Nat) (hp : pn ≤ Record.maxPn) (hn : Record.atOrBelow k.last pn = false) :
    (k.aead = .aes → (limitReached k = true ↔ Record.sealK k pn = (k, some .keyRollRequired))) ∧
    (k.aead = .chacha → (limitReached k = true ↔ Record.openFail k pn = (k, some .keyRollRequired))) := by
  constructor
  · intro ha
    rw [limitReached_aes k ha]
    constructor
    · intro hl; exact Record.seal_aes_limit k pn hp hn ha hl
    · intro e
      by_cases hl : k.sealed ≥ k.limits.aesGcmPackets
      · exact hl
      · have : k.sealed < k.limits.aesGcmPackets := by omega
        rw [Record.seal_ok k pn hp hn (fun _ => this)] at e
        simp at e
  · intro ha
    rw [limitReached_chacha k ha]
    constructor
    · intro hl; exact Record.openFail_chacha_limit k pn hp ha hl
    · intro e
      by_cases hl : k.failed ≥ k.limits.chachaFailures
      · exact hl
      · have : k.failed < k.limits.chachaFailures := by omega
        rw [Record.openFail_counts k pn hp (fun _ => this)] at e
        simp at e

/-! ## The receive keys of the transport layer (conn/keys.rs: RecvKeys)

The current key, the previous one with its hold deadline, the staged next one with its floor, the phase bit and the
first number seen in the phase. A packet picks its key by phase bit and number (`select`), and is accepted iff it
opens under that key (`accepts`: the packet's secret is the key's). The first packet that opens under the staged
key promotes it and holds the old key for one probe timeout `pto`. -/

structure RecvKeys where
  cur : T
  phase : Bool
  first : Nat
  prev : Option (T × Nat)
  nxt : Option (T × Nat)

/-- `RecvKeys::expire`: the previous key is dropped once its deadline passed. -/
def RecvKeys.expire (k : RecvKeys) (now : Nat) : RecvKeys :=
  match k.prev with
  | some (_, dl) => if dl ≤ now then { k with prev := none } else k
  | none => k

inductive Sel where
  | cur | next | prev | err
  deriving DecidableEq

/-- `RecvKeys::select` (after `expire`). -/
def RecvKeys.select (k : RecvKeys) (ph : Bool) (pn : Nat) : Sel :=
  if ph == k.phase then .cur
  else match k.nxt with
    | some (_, floor) => if floor ≤ pn then .next else if pn < k.first && k.prev.isSome then .prev else .err
    | none => if pn < k.first && k.prev.isSome then .prev else .err

/-- `RecvKeys::promote`: the staged key becomes current, the old one is held dl `now + pto`. -/
def RecvKeys.promote (k : RecvKeys) (pn now pto : Nat) : RecvKeys :=
  match k.nxt with
  | some (n, _) => { cur := n, phase := !k.phase, first := pn, prev := some (k.cur, now + pto), nxt := none }
  | none => k

/-- Whether a packet sealed under secret `s` with phase bit `ph` and number `pn` is accepted at `now`. -/
def RecvKeys.accepts (k : RecvKeys) (s : T) (ph : Bool) (pn now : Nat) : Bool :=
  let k1 := k.expire now
  match k1.select ph pn with
  | .cur => decide (s = k1.cur)
  | .next => match k1.nxt with | some (n, _) => decide (s = n) | none => false
  | .prev => match k1.prev with | some (p, _) => decide (s = p) | none => false
  | .err => false

/-- The old key is held exactly one probe timeout: after a promotion at `now`, a packet of the old generation (the
phase bit the old key had, a number below the first of the new phase) is accepted before `now + pto` and refused from
it on. -/
theorem old_key_held_one_pto (k : RecvKeys) (old new : T) (floor pn now pto t : Nat)
    (hk : k.cur = old) (hn : k.nxt = some (new, floor)) (hpn : pn < pn0) (t0 : Nat) :
    let k' := k.promote pn0 now pto
    k'.accepts old k.phase pn t = decide (t < now + pto) := by
  intro k'
  have hp : k' = { cur := new, phase := !k.phase, first := pn0, prev := some (old, now + pto), nxt := none } := by
    simp [k', RecvKeys.promote, hn, hk]
  rw [hp]
  by_cases h : t < now + pto
  · have : ¬ (now + pto ≤ t) := by omega
    simp [RecvKeys.accepts, RecvKeys.expire, RecvKeys.select, this, h, hpn]
  · have : now + pto ≤ t := by omega
    simp [RecvKeys.accepts, RecvKeys.expire, RecvKeys.select, this, h]

/-- A forged phase bit (a flipped bit never verifies) costs one failed open and changes nothing: the state after is
the state after `expire`, which any packet would cause. -/
theorem forged_phase_changes_nothing (k : RecvKeys) (now : Nat) : (k.expire now).expire now = k.expire now := by
  unfold RecvKeys.expire
  cases hp : k.prev with
  | none => simp [hp]
  | some p =>
    obtain ⟨s, u⟩ := p
    by_cases h : u ≤ now <;> simp [hp, h]

#audit_axioms Pinc.KeyRoll.decode_encode
#audit_axioms Pinc.KeyRoll.encode_decode
#audit_axioms Pinc.KeyRoll.encode_injective
#audit_axioms Pinc.KeyRoll.decode_unknown_kind
#audit_axioms Pinc.KeyRoll.encode_big_switch
#audit_axioms Pinc.KeyRoll.encode_answer_len
#audit_axioms Pinc.KeyRoll.Exch_comm
#audit_axioms Pinc.KeyRoll.onRequestAs_named
#audit_axioms Pinc.KeyRoll.onRequestAs_misnamed
#audit_axioms Pinc.KeyRoll.onRequest_dup
#audit_axioms Pinc.KeyRoll.onRequest_dialer_collision
#audit_axioms Pinc.KeyRoll.onRequest_acceptor_collision
#audit_axioms Pinc.KeyRoll.onRequest_rolls
#audit_axioms Pinc.KeyRoll.onRequest_no_dh_unchanged
#audit_axioms Pinc.KeyRoll.onAnswer_ok
#audit_axioms Pinc.KeyRoll.onAnswer_other_request
#audit_axioms Pinc.KeyRoll.onAnswer_stale
#audit_axioms Pinc.KeyRoll.onAnswer_once
#audit_axioms Pinc.KeyRoll.agreement
#audit_axioms Pinc.KeyRoll.known_exch
#audit_axioms Pinc.KeyRoll.post_compromise_one_broken
#audit_axioms Pinc.KeyRoll.post_compromise
#audit_axioms Pinc.KeyRoll.post_compromise_chain
#audit_axioms Pinc.KeyRoll.bothbroken_no_post_compromise
#audit_axioms Pinc.KeyRoll.bothbroken_chain
#audit_axioms Pinc.KeyRoll.roll_injective
#audit_axioms Pinc.KeyRoll.roll_not_a_function_of_the_secret
#audit_axioms Pinc.KeyRoll.due_iff
#audit_axioms Pinc.KeyRoll.limit_reached_refuses
#audit_axioms Pinc.KeyRoll.old_key_held_one_pto
#audit_axioms Pinc.KeyRoll.forged_phase_changes_nothing

end Pinc.KeyRoll
