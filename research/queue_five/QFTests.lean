import QFField

/-! # Charge and First compared with the open Copy calculation

An internal occurrence of failure is interpreted as false for the
first implication, and true for the second one. Every reached word
in the second application has already passed the first implication.
-/

namespace Matching.Adversary.Five

variable {M E F T : Type}

def Zero (n : Nat) (b : Bool) := n = 0 → b = true
def Wins (n : Nat) (b : Bool) := n = 1 → b = true

theorem charge_zero (j : Slot) :
    Respect Zero (charge M E j) (copyOp M E j false) where
  fail := by intro h; cases h
  stop := by intro _ _ _ _ _ _ _ h; cases h
  move := by
    intro m u u' v v' k k' hu hv hk h
    have z : Zero 3 false := by intro e; cases e
    have y := hk (fields_set z (hu j)) (tagged_black z) h
    exact hk (fields_set z (i := j) (p := u j)
      (q := constU (k' (set false j (u' j)) (black false)))
      (fun _ _ _ _ => y)) (tagged_black z) h

theorem first_wins (j : Slot) :
    Respect Wins (first M E j) (copyOp M E j true) where
  fail := fun _ => rfl
  stop := fun _ _ _ _ _ _ _ _ => rfl
  move := by
    intro m u u' v v' k k' hu hv hk h
    have z : Wins 3 true := fun _ => rfl
    have r : Unary Wins (constU (u j 3)) (u' j) :=
      fun _ _ _ => hu j (by intro e; cases e)
    have y := hk (fields_set z r) (tagged_black z) h
    exact hk (fields_set z (i := j) (p := constU (u j 3))
      (q := constU (k' (set true j (u' j)) (black true)))
      (fun _ _ _ _ => y)) (tagged_black z) h

def check (live : F → Bool) (r : F) (b : Bool) := live r && b

def Strict (p : F → U Nat) (live : F → Bool) :=
  ∀ r x, p r x = 0 → live r = true ∧ x = 0

def ready (live : F → Bool) (w : List F) := ∀ f ∈ w, live f = true

theorem checks_true (live : F → Bool) (w : List F) (b : Bool) :
    applyWord (check live) w b = true ↔ ready live w ∧ b = true := by
  induction w with
  | nil => simp [ready]
  | cons f w ih =>
    simp only [apply_cons, check, Bool.and_eq_true] at *
    rw [ih]
    simp [ready, and_assoc]

def usable (j : Slot) (live : F → Bool) (u : Field M E F T) :=
  ∃ w, clean j u w ∧ ready live w

theorem strict_field (j : Slot) {p : F → U Nat} {live : F → Bool}
    (s : Strict p live) (u : Field M E F T) (x : Nat)
    (h : trial (charge M E j) j p u x = 0) : usable j live u ∧ x = 0 := by
  let z : Option Empty → Bool := push (decide (x = 0)) void
  have b : Zero 3 false := by intro e; cases e
  have c (r : F) : Unary Zero (p r) (check live r) := by
    intro v y vy eq
    obtain ⟨hl, hv⟩ := s r v eq
    simp [check, hl, vy hv]
  have e : read false (check live) z (record j u) = true := by
    rw [read_record]
    apply transfer (charge_zero j) u (p := place 3 j p) (q := black 3)
      (z := push x void) (fun r => fields_set b (c r)) (fun _ _ _ _ _ _ _ => b) _ h
    rintro (_|a)
    · intro eq
      exact decide_eq_true eq
    · cases a
  rw [read, checks_true] at e
  obtain ⟨w,hw⟩ := e
  cases he : record j u with
  | mk l t =>
    rw [he] at hw w
    cases t with
    | none => cases hw
    | some y =>
      cases y with
      | none => exact ⟨⟨l,he,w⟩, of_decide_eq_true hw⟩
      | some a => cases a

def headWins (p : F → Nat) (w : List F) := ∃ f l, w = f :: l ∧ p f = 1

theorem field_first (j : Slot) (p : F → Nat)
    {u : Field M E F T} {w : List F} (h : clean j u w)
    (a : trial (first M E j) j (fun f => constU (p f)) u 3 = 1) :
    headWins p w := by
  let z : Option Empty → Bool := push false void
  let values : F → U Bool := fun f => constU (decide (p f = 1))
  have b : Wins 3 true := fun _ => rfl
  have c (r : F) : Unary Wins (constU (p r)) (values r) := by
    intro x y _ e
    exact decide_eq_true e
  have e : read true values z (record j u) = true := by
    rw [read_record]
    apply transfer (first_wins j) u (p := place 3 j (fun f => constU (p f)))
      (q := black 3) (z := push 3 void) (fun r => fields_set b (c r))
      (fun _ _ _ _ _ _ _ => b) _ a
    rintro (_|x)
    · intro eq
      cases eq
    · cases x
  unfold clean at h
  rw [h] at e
  cases w with
  | nil => cases e
  | cons f l => exact ⟨f,l,rfl,of_decide_eq_true e⟩

end Matching.Adversary.Five
