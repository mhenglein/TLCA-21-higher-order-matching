import StirlingBoundWitness

/-!
Source measure and head inversion. In Definition 6.1 the block under
an argument edge is an atomic leaf, including the dummy lambda at ground
type. Hence going down an argument edge costs one simple tile, regardless
of how many siblings or lambdas there are. A bare head costs zero.
-/
namespace Matching.StirlingBound
noncomputable section

variable {I : Type} {Γ : Ctx} {A a b : Ty}

/-- Definition 7.9. The function part of an application traverses the
    same spine. Only a descent into an argument pays for the head. -/
def tiles : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat
  | _, _, .var _ | _, _, .con _ => 0
  | _, _, .lam t => tiles t
  | _, _, .app f u => max (tiles f) (tiles u + 1)

inductive Path : {Γ : Ctx} → {a : Ty} → Tm Γ a → Nat → Prop where
  | var {Γ : Ctx} {a : Ty} (i : Var Γ a) : Path (.var i) 0
  | con {Γ : Ctx} {a : Ty} (i : Nat) : Path (.con i : Tm Γ a) 0
  | lam {Γ : Ctx} {a b : Ty} {t : Tm (a :: Γ) b} : Path t n → Path (.lam t) n
  | earlier {Γ : Ctx} {a b : Ty} {f : Tm Γ (a ⇒ b)} {u : Tm Γ a} : Path f n → Path (.app f u) n
  | child {Γ : Ctx} {a b : Ty} {f : Tm Γ (a ⇒ b)} {u : Tm Γ a} : Path u n → Path (.app f u) (n+1)

theorem path_le {t : Tm Γ a} {n : Nat} (h : Path t n) : n ≤ tiles t := by
  induction h with
  | var | con => exact Nat.le_refl _
  | lam _ ih => exact ih
  | earlier _ ih => exact Nat.le_trans ih (Nat.le_max_left _ _)
  | child _ ih => exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_max_right _ _)

theorem longest_path (t : Tm Γ a) : Path t (tiles t) := by
  induction t with
  | var i => exact .var i
  | con i => exact .con i
  | lam t h => exact .lam h
  | app f u hf hu =>
    rw [tiles]
    rcases Nat.le_total (tiles f) (tiles u+1) with h | h
    · rw [Nat.max_eq_right h]; exact .child hu
    · rw [Nat.max_eq_left h]; exact .earlier hf

/-- An initial segment of a saturated long spine. -/
inductive PrefixOf (t : Tm Γ o) : {a : Ty} → Tm Γ a → Prop where
  | done : PrefixOf t t
  | step {a b : Ty} {f : Tm Γ (a ⇒ b)} {u : Tm Γ a} :
      Long u → PrefixOf t (.app f u) → PrefixOf t f

variable {t : Tm Γ o}

theorem origin {f : Tm Γ a} (h : Head f) (p : PrefixOf t f) :
    (∃ a i, PrefixOf t (.con i : Tm Γ a)) ∨
    (∃ a, ∃ i : Var Γ a, PrefixOf t (.var i)) := by
  induction f with
  | var i => exact .inr ⟨_,i,p⟩
  | con i => exact .inl ⟨_,i,p⟩
  | lam => cases h
  | app _ _ ih _ =>
    cases h with
    | app k l => exact ih k (.step l p)

theorem finish {f : Tm Γ o} (p : PrefixOf t f) : t = f := by
  cases p; rfl

theorem more {f : Tm Γ (a ⇒ b)} (p : PrefixOf t f) :
    ∃ u, Long u ∧ PrefixOf t (.app f u) := by
  cases p with
  | step l z => exact ⟨_,l,z⟩

theorem open_lam {f : Tm Γ (a ⇒ b)} (l : Long f) :
    ∃ u, Long u ∧ f = .lam u := by
  cases l with
  | lam h => exact ⟨_,h,rfl⟩

inductive Allowed (A : Ty) : Ty → Prop where
  | val : Allowed A o
  | bit : Allowed A B
  | low : Allowed A Z
  | high : Allowed A U
  | ask : Allowed A (Y A)

def Legal (A : Ty) (Γ : Ctx) := ∀ {a}, Var Γ a → Allowed A a

theorem legal_cons (h : Legal A Γ) (k : Allowed A a) : Legal A (a :: Γ) := by
  intro b i
  cases i with
  | vz => exact k
  | vs i => exact h i

theorem legal_three (h : Legal A Γ) (k : Allowed A a) : Legal A (o :: o :: a :: Γ) :=
  legal_cons (legal_cons (legal_cons h k) .val) .val

theorem legal_seven (h : Legal A Γ) : Legal A (FiveCtx Γ) :=
  legal_three (legal_cons (legal_cons (legal_cons (legal_cons h .bit) .bit) .bit) .bit) .bit

/-- The model erases arbitrary other rigid spines, including symbols of
    arbitrary order or using other atoms. Only F at its exact type is identity. -/
abbrev Two (_ : Nat) := Bool

def zeroVal : (a : Ty) → Val Two a
  | .atom _ => false
  | .arr _ b => fun _ => zeroVal b

def model : Constants Two := fun a i =>
  if h : a = o then h.symm ▸ (show Val Two o from decide (i = 1))
  else if k : a = (o ⇒ o) then
    k.symm ▸ (show Val Two (o ⇒ o) from if i = 2 then id else fun _ => false)
  else zeroVal a

theorem zero_spine {f : Tm Γ a} (p : PrefixOf t f) (e : Assignment Two Γ)
    (v : eval model e f = zeroVal a) : eval model e t = false := by
  induction p with
  | done => exact v
  | step _ _ ih => apply ih; rw [eval,v]; rfl

/-- F is the sole rigid head that requires descent into an argument. -/
theorem rigid_cases {i : Nat} (p : PrefixOf t (.con i : Tm Γ a)) :
    (∃ b : Bool, ∀ e : Assignment Two Γ, eval model e t = b) ∨
    (∃ u : Tm Γ o, Long u ∧ t = .app (.con 2) u) := by
  by_cases h : a = o
  · subst a
    rw [finish p]
    exact .inl ⟨_,fun _ => rfl⟩
  by_cases k : a = (o ⇒ o)
  · subst a
    obtain ⟨u,l,s⟩ := more p
    by_cases n : i = 2
    · subst i; exact .inr ⟨_,l,finish s⟩
    · rw [finish s]
      exact .inl ⟨false,fun e => by simp [eval,model,n,o]; rfl⟩
  · exact .inl ⟨false,fun e => zero_spine p e (by simp [eval,model,h,k])⟩

theorem model_goal (w b : Bool) : eval model vacant (goal w b) = b := by
  cases w <;> cases b <;> rfl

theorem model_test (p : Experiment I A) (leaf : (I → Bool) → Bool) :
    eval model vacant (test p leaf) =
      fun q => run p.tests.dom (fun i => q (p.table.val Two i)) leaf := by
  funext q
  rw [test_eval]
  simp only [model_goal]
  rfl

end
end Matching.StirlingBound
