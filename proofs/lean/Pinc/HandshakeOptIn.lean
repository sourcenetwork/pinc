import Pinc.HandshakeEarly

/-!
# Early data is opt-in

Early data (0-RTT) is the data a resuming side sends with its first message, before the other side has answered. It is
sealed with a key made from the ticket alone, the early key. Each node chooses whether it takes part
(`InitiatorParams::early_data` in initiator.rs, `ResponderConfig::early_data` in responder.rs), and a node that did not
opt in never makes the key: it can neither seal a 0-RTT packet nor open one.

The handshake system of `HandshakeSys` is the one in which every node opted in. This file is the system in which the
nodes chose, `on n` saying whether node `n` did, and shows two things about it:

* a session of a node that did not opt in never holds an early key (`earlyOptIn`);
* nothing else changes: its reachable states are exactly those of the system of `HandshakeSys` with the early keys of
  the other nodes blanked (`ReachE_iff`). So every theorem about the messages, the session keys, the peers and the
  tickets holds whatever the nodes chose, and a resumption that completes with early data completes without it.

The last theorem uses the second point: a ticket resumes one session at most, early data or not (`ticketOnce`).
-/

namespace Pinc.Hs
open Term

/-! ## The machines of a node that chose

`ed` is the choice of the node: `true` when it opted in. -/

/-- The state of an initiator session of a node that chose `ed`: without the opt-in there is no early key. -/
def IState.opt (ed : Bool) (st : IState) : IState := if ed then st else { st with early := nil }

/-- The same for a responder session. -/
def RState.opt (ed : Bool) (st : RState) : RState := if ed then st else { st with early := nil }

/-- The events the host of a node that chose `ed` sees: without the opt-in, not the one that hands over the early
keys. -/
def evOpt (ed : Bool) (ev : List Ev) : List Ev := if ed then ev else ev.filter (· ≠ .early)

/-- `Initiator::new` of a node that chose `ed`. -/
def INewE (ed : Bool) (n k peer : Nat) (al : Term) (short : Bool) (tk : Option Tk) : IRes :=
  let r := INew n k peer al short tk
  { r with st := r.st.opt ed, ev := evOpt ed r.ev }

/-- `Responder::handle` of a node that chose `ed`. -/
def RHandleE (ed : Bool) (st : RState) (n k : Nat) (sto : Store) (m : Msg) (cs : List (List Nat)) : RRes :=
  let r := RHandle st n k sto m cs
  { r with st := r.st.opt ed, ev := evOpt ed r.ev }

/-! ## The system of nodes that chose -/

/-- A global state with the early keys of the nodes that did not opt in blanked. -/
def G.opt (on : Nat → Bool) (g : G) : G :=
  { g with ist := fun s => (g.ist s).opt (on s.1), rst := fun s => (g.rst s).opt (on s.1) }

/-- The states the system can reach when node `n` opted in exactly if `on n`: every step is one of `StepK`, after which
the nodes that did not opt in hold no early key. The two functions that make early keys are `INew` and `RHandle`, so
this is the system whose nodes run `INewE` and `RHandleE`. -/
inductive ReachE (kn : Term → Prop) (on : Nat → Bool) (K C : Nat) : G → Prop
  | init : ReachE kn on K C (G0 K C)
  | step {g g' : G} : ReachE kn on K C g → StepK kn g g' → ReachE kn on K C (g'.opt on)

/-! ## Nothing reads the early key

Blanking the early key before a step or only after it gives the same state, and the step sends the same messages, makes
the same signatures and issues the same tickets. -/

@[simp] theorem IState.opt_opt (b : Bool) (st : IState) : (st.opt b).opt b = st.opt b := by cases b <;> rfl
@[simp] theorem RState.opt_opt (b : Bool) (st : RState) : (st.opt b).opt b = st.opt b := by cases b <;> rfl
@[simp] theorem IState.opt_ph (b : Bool) (st : IState) : (st.opt b).ph = st.ph := by cases b <;> rfl
@[simp] theorem RState.opt_ph (b : Bool) (st : RState) : (st.opt b).ph = st.ph := by cases b <;> rfl
@[simp] theorem IState.opt_acc (b : Bool) (st : IState) : (st.opt b).acc = st.acc := by cases b <;> rfl
@[simp] theorem IState.opt_peer (b : Bool) (st : IState) : (st.opt b).peer = st.peer := by cases b <;> rfl
@[simp] theorem IState.opt_resumed (b : Bool) (st : IState) : (st.opt b).resumed = st.resumed := by cases b <;> rfl
@[simp] theorem IState.opt_tids (b : Bool) (st : IState) : (st.opt b).tids = st.tids := by cases b <;> rfl
@[simp] theorem IState.opt_thf (b : Bool) (st : IState) : (st.opt b).thf = st.thf := by cases b <;> rfl
@[simp] theorem RState.opt_thf (b : Bool) (st : RState) : (st.opt b).thf = st.thf := by cases b <;> rfl
@[simp] theorem RState.opt_mytids (b : Bool) (st : RState) : (st.opt b).mytids = st.mytids := by cases b <;> rfl
@[simp] theorem RState.opt_resumed (b : Bool) (st : RState) : (st.opt b).resumed = st.resumed := by cases b <;> rfl
@[simp] theorem RState.opt_tpsk (b : Bool) (st : RState) : (st.opt b).tpsk = st.tpsk := by cases b <;> rfl

theorem IHandle_opt (b : Bool) (st : IState) (n : Nat) (m : Msg) :
    (IHandle (st.opt b) n m).st.opt b = (IHandle st n m).st.opt b ∧
      (IHandle (st.opt b) n m).out = (IHandle st n m).out := by
  cases b
  · simp only [IState.opt, IHandle, Bool.false_eq_true, ite_false]
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem IKey_opt (b : Bool) (st : IState) (n : Nat) (kind : KRes) :
    (IKey (st.opt b) n kind).st.opt b = (IKey st n kind).st.opt b ∧
      (IKey (st.opt b) n kind).out = (IKey st n kind).out ∧ (IKey (st.opt b) n kind).sg = (IKey st n kind).sg := by
  cases b
  · have ha : ikAuth { st with early := nil } n ↔ ikAuth st n := Iff.rfl
    simp only [IState.opt, IKey, Bool.false_eq_true, ite_false, ha]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem IRetransmit_opt (b : Bool) (st : IState) (n : Nat) :
    (IRetransmit n (st.opt b)).st.opt b = (IRetransmit n st).st.opt b ∧
      (IRetransmit n (st.opt b)).out = (IRetransmit n st).out := by
  cases b
  · simp only [IState.opt, IRetransmit, Bool.false_eq_true, ite_false]
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem IShed_opt (b : Bool) (st : IState) : (IShed (st.opt b)).opt b = (IShed st).opt b := by cases b <;> rfl

theorem RHandle_opt (b : Bool) (st : RState) (n k : Nat) (sto : Store) (m : Msg) (cs : List (List Nat)) :
    (RHandle (st.opt b) n k sto m cs).st.opt b = (RHandle st n k sto m cs).st.opt b ∧
      (RHandle (st.opt b) n k sto m cs).out = (RHandle st n k sto m cs).out ∧
      (RHandle (st.opt b) n k sto m cs).sto = (RHandle st n k sto m cs).sto ∧
      (RHandle (st.opt b) n k sto m cs).iss = (RHandle st n k sto m cs).iss := by
  cases b
  · simp only [RState.opt, RHandle, Bool.false_eq_true, ite_false]
    split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · cases m.ty <;> dsimp only
      case init =>
        simp only [RInitial]
        repeat' split
        all_goals exact ⟨rfl, rfl, rfl, rfl⟩
      case fin =>
        have h1 : rfIs { st with early := nil } n sto m cs = rfIs st n sto m cs := rfl
        have h2 : rfT4 { st with early := nil } m = rfT4 st m := rfl
        simp only [RFinish, h1, h2]
        repeat' split
        all_goals exact ⟨rfl, rfl, rfl, rfl⟩
      case hello =>
        simp only [RHello, RRepeat]
        repeat' split
        all_goals exact ⟨rfl, rfl, rfl, rfl⟩
      all_goals exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem RKey_opt (b : Bool) (st : RState) (n k : Nat) (sto : Store) (kind : KRes) :
    (RKey (st.opt b) n k sto kind).st.opt b = (RKey st n k sto kind).st.opt b ∧
      (RKey (st.opt b) n k sto kind).out = (RKey st n k sto kind).out ∧
      (RKey (st.opt b) n k sto kind).sg = (RKey st n k sto kind).sg := by
  cases b
  · simp only [RState.opt, RKey, Bool.false_eq_true, ite_false]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem RRetransmit_opt (b : Bool) (st : RState) (sto : Store) :
    (RRetransmit (st.opt b) sto).out = (RRetransmit st sto).out := by
  cases b
  · simp only [RState.opt, RRetransmit, Bool.false_eq_true, ite_false]
    split <;> rfl
  · rfl

theorem RShed_opt (b : Bool) (st : RState) : (RShed (st.opt b)).opt b = (RShed st).opt b := by
  cases b
  · simp only [RState.opt, RShed, Bool.false_eq_true, ite_false]
    split <;> rfl
  · rfl

/-! ## The same for a step of the whole system -/

theorem updI_opt (on : Nat → Bool) (f : Nat × Nat → IState) (s : Nat × Nat) (v v' : IState)
    (h : v.opt (on s.1) = v'.opt (on s.1)) :
    (fun x => (upd (fun y => (f y).opt (on y.1)) s v x).opt (on x.1)) = fun x => (upd f s v' x).opt (on x.1) := by
  funext x
  by_cases e : x = s
  · subst e; simp only [upd_same, h]
  · simp only [upd_ne _ _ _ _ e, IState.opt_opt]

theorem updR_opt (on : Nat → Bool) (f : Nat × Nat → RState) (s : Nat × Nat) (v v' : RState)
    (h : v.opt (on s.1) = v'.opt (on s.1)) :
    (fun x => (upd (fun y => (f y).opt (on y.1)) s v x).opt (on x.1)) = fun x => (upd f s v' x).opt (on x.1) := by
  funext x
  by_cases e : x = s
  · subst e; simp only [upd_same, h]
  · simp only [upd_ne _ _ _ _ e, RState.opt_opt]

theorem G.opt_opt (on : Nat → Bool) (g : G) : (g.opt on).opt on = g.opt on := by
  simp only [G.opt, IState.opt_opt, RState.opt_opt]

theorem AcceptTids_opt (on : Nat → Bool) (g : G) (s : Nat × Nat) (tids : List Term) :
    AcceptTids (g.opt on) s tids ↔ AcceptTids g s tids := by
  simp only [AcceptTids, G.opt, IState.opt_resumed, IState.opt_tids, IState.opt_peer, IState.opt_thf, RState.opt_ph,
    RState.opt_thf, RState.opt_mytids]

/-- What a step does to a state whose early keys were blanked is what it does to the state itself, blanked. -/
theorem step_opt {kn : Term → Prop} (on : Nat → Bool) (g : G) :
    (∀ g', StepK kn g g' → ∃ h, StepK kn (g.opt on) h ∧ h.opt on = g'.opt on) ∧
      (∀ h, StepK kn (g.opt on) h → ∃ g', StepK kn g g' ∧ h.opt on = g'.opt on) := by
  -- each action gives equal results from the two states
  have eStart : ∀ s peer al short take,
      (stepIStart (g.opt on) s peer al short take).opt on = (stepIStart g s peer al short take).opt on := by
    intro s peer al short take
    simp only [stepIStart, G.opt, RState.opt_opt, updI_opt on g.ist s _ _ rfl]
    rfl
  have eRecv : ∀ s m, (stepIRecv (g.opt on) s m).opt on = (stepIRecv g s m).opt on := by
    intro s m
    obtain ⟨h1, h2⟩ := IHandle_opt (on s.1) (g.ist s) s.1 m
    simp only [stepIRecv, G.opt, RState.opt_opt, updI_opt on g.ist s _ _ h1, h2]
    rfl
  have eAnswer : ∀ s kind, (stepIAnswer (g.opt on) s kind).opt on = (stepIAnswer g s kind).opt on := by
    intro s kind
    obtain ⟨h1, h2, h3⟩ := IKey_opt (on s.1) (g.ist s) s.1 kind
    simp only [stepIAnswer, G.opt, RState.opt_opt, updI_opt on g.ist s _ _ h1, h2, h3]
    rfl
  have eRetrans : ∀ s, (stepIRetrans (g.opt on) s).opt on = (stepIRetrans g s).opt on := by
    intro s
    obtain ⟨h1, h2⟩ := IRetransmit_opt (on s.1) (g.ist s) s.1
    simp only [stepIRetrans, G.opt, RState.opt_opt, updI_opt on g.ist s _ _ h1, h2]
    rfl
  have eShed : ∀ s, (stepIShed (g.opt on) s).opt on = (stepIShed g s).opt on := by
    intro s
    simp only [stepIShed, G.opt, RState.opt_opt, updI_opt on g.ist s _ _ (IShed_opt (on s.1) (g.ist s))]
  have eAccept : ∀ s tids, (stepIAccept (g.opt on) s tids).opt on = (stepIAccept g s tids).opt on := by
    intro s tids
    have h1 : ({ (g.ist s).opt (on s.1) with acc := true } : IState).opt (on s.1)
        = ({ g.ist s with acc := true } : IState).opt (on s.1) := by cases on s.1 <;> rfl
    have h2 : acceptTks ((g.ist s).opt (on s.1)) tids = acceptTks (g.ist s) tids := by cases on s.1 <;> rfl
    simp only [stepIAccept, G.opt, RState.opt_opt, updI_opt on g.ist s _ _ h1, h2]
  have rRecv : ∀ s m cs, (stepRRecv (g.opt on) s m cs).opt on = (stepRRecv g s m cs).opt on := by
    intro s m cs
    obtain ⟨h1, h2, h3, h4⟩ := RHandle_opt (on s.1) (g.rst s) s.1 s.2 (g.sto s.1) m cs
    simp only [stepRRecv, G.opt, IState.opt_opt, updR_opt on g.rst s _ _ h1, h2, h3, h4]
    rfl
  have rAnswer : ∀ s kind, (stepRAnswer (g.opt on) s kind).opt on = (stepRAnswer g s kind).opt on := by
    intro s kind
    obtain ⟨h1, h2, h3⟩ := RKey_opt (on s.1) (g.rst s) s.1 s.2 (g.sto s.1) kind
    simp only [stepRAnswer, G.opt, IState.opt_opt, updR_opt on g.rst s _ _ h1, h2, h3]
    rfl
  have rRetrans : ∀ s, (stepRRetrans (g.opt on) s).opt on = (stepRRetrans g s).opt on := by
    intro s
    simp only [stepRRetrans, G.opt, IState.opt_opt, RState.opt_opt, RRetransmit_opt]
    rfl
  have rShed : ∀ s, (stepRShed (g.opt on) s).opt on = (stepRShed g s).opt on := by
    intro s
    simp only [stepRShed, G.opt, IState.opt_opt, updR_opt on g.rst s _ _ (RShed_opt (on s.1) (g.rst s))]
  constructor
  · intro g' hs
    cases hs with
    | iStart s peer al short take h1 h2 h3 =>
      exact ⟨_, .iStart _ s peer al short take h1 (by simpa [G.opt] using h2) h3, eStart ..⟩
    | iRecv s m h1 h2 => exact ⟨_, .iRecv _ s m h1 h2, eRecv ..⟩
    | iAnswer s kind h1 h2 => exact ⟨_, .iAnswer _ s kind h1 (by simpa [G.opt] using h2), eAnswer ..⟩
    | iRetrans s h1 h2 => exact ⟨_, .iRetrans _ s h1 (by simpa [G.opt] using h2), eRetrans ..⟩
    | iShed s h1 h2 => exact ⟨_, .iShed _ s h1 (by simpa [G.opt] using h2), eShed ..⟩
    | iAccept s tids h1 h2 h3 h4 h5 =>
      exact ⟨_, .iAccept _ s tids h1 (by simpa [G.opt] using h2) (by simpa [G.opt] using h3)
        (by simpa [G.opt] using h4) ((AcceptTids_opt on g s tids).mpr h5), eAccept ..⟩
    | rRecv s m cs h1 h2 => exact ⟨_, .rRecv _ s m cs h1 h2, rRecv ..⟩
    | rAnswer s kind h1 h2 => exact ⟨_, .rAnswer _ s kind h1 (by simpa [G.opt] using h2), rAnswer ..⟩
    | rRetrans s h1 h2 => exact ⟨_, .rRetrans _ s h1 (by simpa [G.opt] using h2), rRetrans ..⟩
    | rShed s h1 => exact ⟨_, .rShed _ s h1, rShed ..⟩
    | expire n i sl h1 h2 h3 h4 =>
      exact ⟨_, .expire _ n i sl h1 h2 h3 h4, by simp only [stepExpire, G.opt, IState.opt_opt, RState.opt_opt]⟩
    | expireC n i sl h1 h2 h3 h4 =>
      exact ⟨_, .expireC _ n i sl h1 h2 h3 h4, by simp only [stepExpireC, G.opt, IState.opt_opt, RState.opt_opt]⟩
    | «export» n mx h1 =>
      exact ⟨_, .export _ n mx h1, by simp only [stepExport, G.opt, IState.opt_opt, RState.opt_opt]⟩
    | restore n drop h1 =>
      exact ⟨_, .restore _ n drop h1, by simp only [stepRestore, G.opt, IState.opt_opt, RState.opt_opt]⟩
    | restart n h1 =>
      exact ⟨_, .restart _ n h1, by simp only [stepRestart, G.opt, IState.opt_opt, RState.opt_opt]⟩
  · intro h hs
    cases hs with
    | iStart s peer al short take h1 h2 h3 =>
      exact ⟨_, .iStart _ s peer al short take h1 (by simpa [G.opt] using h2) h3, eStart ..⟩
    | iRecv s m h1 h2 => exact ⟨_, .iRecv _ s m h1 h2, eRecv ..⟩
    | iAnswer s kind h1 h2 => exact ⟨_, .iAnswer _ s kind h1 (by simpa [G.opt] using h2), eAnswer ..⟩
    | iRetrans s h1 h2 => exact ⟨_, .iRetrans _ s h1 (by simpa [G.opt] using h2), eRetrans ..⟩
    | iShed s h1 h2 => exact ⟨_, .iShed _ s h1 (by simpa [G.opt] using h2), eShed ..⟩
    | iAccept s tids h1 h2 h3 h4 h5 =>
      exact ⟨_, .iAccept _ s tids h1 (by simpa [G.opt] using h2) (by simpa [G.opt] using h3)
        (by simpa [G.opt] using h4) ((AcceptTids_opt on g s tids).mp h5), eAccept ..⟩
    | rRecv s m cs h1 h2 => exact ⟨_, .rRecv _ s m cs h1 h2, rRecv ..⟩
    | rAnswer s kind h1 h2 => exact ⟨_, .rAnswer _ s kind h1 (by simpa [G.opt] using h2), rAnswer ..⟩
    | rRetrans s h1 h2 => exact ⟨_, .rRetrans _ s h1 (by simpa [G.opt] using h2), rRetrans ..⟩
    | rShed s h1 => exact ⟨_, .rShed _ s h1, rShed ..⟩
    | expire n i sl h1 h2 h3 h4 =>
      exact ⟨_, .expire _ n i sl h1 h2 h3 h4, by simp only [stepExpire, G.opt, IState.opt_opt, RState.opt_opt]⟩
    | expireC n i sl h1 h2 h3 h4 =>
      exact ⟨_, .expireC _ n i sl h1 h2 h3 h4, by simp only [stepExpireC, G.opt, IState.opt_opt, RState.opt_opt]⟩
    | «export» n mx h1 =>
      exact ⟨_, .export _ n mx h1, by simp only [stepExport, G.opt, IState.opt_opt, RState.opt_opt]⟩
    | restore n drop h1 =>
      exact ⟨_, .restore _ n drop h1, by simp only [stepRestore, G.opt, IState.opt_opt, RState.opt_opt]⟩
    | restart n h1 =>
      exact ⟨_, .restart _ n h1, by simp only [stepRestart, G.opt, IState.opt_opt, RState.opt_opt]⟩

theorem G0_opt (on : Nat → Bool) (K C : Nat) : (G0 K C).opt on = G0 K C := by
  simp only [G.opt, G0]
  congr 1 <;> funext s <;> cases on s.1 <;> rfl

/-- The choice of early data changes nothing but the early keys: the states the system reaches when the nodes chose are
exactly the states it reaches when all opted in, with the early keys of the others blanked. Read from left to right,
every property of the messages, the session keys, the peers and the tickets carries over; from right to left, whatever
completes with early data completes without it. -/
theorem ReachE_iff {kn : Term → Prop} (on : Nat → Bool) (K C : Nat) (g : G) :
    ReachE kn on K C g ↔ ∃ g0, ReachK kn K C g0 ∧ g = g0.opt on := by
  constructor
  · intro h
    induction h with
    | init => exact ⟨_, .init, (G0_opt on K C).symm⟩
    | step _ hs ih =>
      obtain ⟨g0, h0, rfl⟩ := ih
      obtain ⟨g1, h1, e⟩ := (step_opt on g0).2 _ hs
      exact ⟨g1, .step h0 h1, e⟩
  · rintro ⟨g0, h0, rfl⟩
    induction h0 with
    | init => rw [G0_opt]; exact .init
    | step _ hs ih =>
      obtain ⟨h, h1, e⟩ := (step_opt on _).1 _ hs
      rw [← e]
      exact .step ih h1

/-! ## What the opt-in promises -/

/-- Early data is opt-in: no session of a node that did not opt in ever holds an early key, on either side, whatever the
other side chose and whatever the attacker sends (`EarlyOptIn` of `Handshake.tla`). -/
theorem earlyOptIn {kn : Term → Prop} {on : Nat → Bool} {K C : Nat} {g : G} (h : ReachE kn on K C g) (s : Nat × Nat)
    (hs : on s.1 = false) : (g.ist s).early = nil ∧ (g.rst s).early = nil := by
  obtain ⟨g0, -, rfl⟩ := (ReachE_iff on K C g).mp h
  simp only [G.opt, IState.opt, RState.opt, hs, Bool.false_eq_true, ite_false, and_self]

/-- A responder session that resumed holds an early key in the system where every node opted in. -/
theorem resumed_early {K C : Nat} {g : G} (h : Reach K C g) (r : Nat × Nat) (hr : (g.rst r).resumed = true) :
    (g.rst r).early ≠ nil := by
  induction h with
  | init => simp [G0] at hr
  | step _ hs ih =>
    cases hs with
    | rRecv s m cs _ _ =>
      simp only [stepRRecv] at hr ⊢
      by_cases e : r = s
      · subst e
        rw [upd_same] at hr ⊢
        rcases RHandle_forms _ r.1 r.2 _ m cs with ⟨_, _, c⟩ | c | ⟨-, c⟩ | ⟨-, c⟩ | ⟨-, c⟩ <;> rw [c] at hr ⊢
        · exact ih hr
        · exact ih hr
        · exact ih hr
        · exact ih hr
        · simp [rhSt]
      · rw [upd_ne _ _ _ _ e] at hr ⊢; exact ih hr
    | rAnswer s kind _ _ =>
      simp only [stepRAnswer] at hr ⊢
      by_cases e : r = s
      · subst e
        rw [upd_same] at hr ⊢
        rcases RKey_cases _ r.1 r.2 _ kind with ⟨c, -⟩ | ⟨-, c, -⟩ | ⟨-, -, c, -⟩ <;> rw [c] at hr ⊢ <;> exact ih hr
      · rw [upd_ne _ _ _ _ e] at hr ⊢; exact ih hr
    | rShed s _ =>
      simp only [stepRShed] at hr ⊢
      by_cases e : r = s
      · subst e
        rw [upd_same] at hr ⊢
        unfold RShed at hr ⊢
        split <;> rename_i c <;> simp only [c, ite_true, ite_false] at hr <;> exact ih hr
      · rw [upd_ne _ _ _ _ e] at hr ⊢; exact ih hr
    | _ => exact ih hr

/-- A ticket resumes one session at most, whether or not the node takes early data: no two responder sessions resumed
from the same pre-shared key (`ZeroRttOnce` of `Handshake.tla`). -/
theorem ticketOnce {on : Nat → Bool} {K C : Nat} {g : G} (h : ReachE Known on K C g) (r1 r2 : Nat × Nat) (hne : r1 ≠ r2)
    (h1 : (g.rst r1).resumed = true) (h2 : (g.rst r2).resumed = true) : (g.rst r1).tpsk ≠ (g.rst r2).tpsk := by
  obtain ⟨g0, h0, rfl⟩ := (ReachE_iff on K C g).mp h
  simp only [G.opt, RState.opt_resumed, RState.opt_tpsk] at h1 h2 ⊢
  exact zeroRttOnce h0 r1 r2 hne (resumed_early h0 r1 h1) (resumed_early h0 r2 h2)

#audit_axioms Pinc.Hs.ReachE_iff
#audit_axioms Pinc.Hs.earlyOptIn
#audit_axioms Pinc.Hs.ticketOnce

end Pinc.Hs
