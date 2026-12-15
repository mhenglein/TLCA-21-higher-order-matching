import Focus

/-! The executable marker test agrees on long terms with checking
    that each branch visits the chosen result atom at most once. -/
namespace Matching.Focus

def cost (i : Nat) (a : Ty) := if a.result = i then 1 else 0

def below (i : Nat) : Code → Nat
  | .var _ | .con _ => 0
  | .lam t => below i t
  | .app a f t => max (below i f) (below i t + cost i a)

def visits (i : Nat) (a : Ty) (t : Code) := below i t + cost i a

theorem none_below (i : Nat) (t : Code) : clearBelow i t = true ↔ below i t = 0 := by
  induction t with
  | var | con => exact iff_of_true rfl rfl
  | lam _ ih => exact ih
  | app a f t ih ih' =>
    simp only [clearBelow,below,Bool.and_eq_true,decide_eq_true_eq,ih,ih',cost]
    split <;> omega

def SpineCount (i : Nat) (t : Tm Γ a) :=
  Head t → (safeAt i none (code t) = true ↔ below i (code t) ≤ 1)

theorem base_count (i : Nat) (t : Tm Γ a) (e : SpineCount i t)
    (flat : ∀ {a b} (s : Tm (a :: Γ) b), code t ≠ code (.lam s)) (h : Long t) :
    Safe i a (code t) ↔ visits i a (code t) ≤ 1 := by
  cases h with
  | @base _ j u l =>
    simp only [Safe,mark,visits,cost,Ty.result,Ty.arity]
    by_cases m : j = i
    · erw [ite_eq_left m,ite_eq_left m]
      rw [safeAt,none_below]
      omega
    · erw [ite_eq_right m,ite_eq_right m,Nat.add_zero]
      exact e l
  | lam => exact False.elim (flat _ rfl)

theorem count (i : Nat) (t : Tm Γ a) :
    (Long t → (Safe i a (code t) ↔ visits i a (code t) ≤ 1)) ∧ SpineCount i t := by
  induction t with
  | @lam a Γ b t ih =>
    constructor
    · intro h
      cases h with
      | lam l =>
        have e : safeAt i (mark i (a ⇒ b)) (code (Tm.lam t)) =
            safeAt i (mark i b) (code t) := by
          rw [code]
          simp only [mark,Ty.result,Ty.arity]
          by_cases m : b.result = i <;> simp only [m,ite_true,ite_false] <;> rfl
        unfold Safe
        rw [e]
        exact (ih.1 l)
    · intro h; cases h
  | var x =>
    have e : SpineCount i (.var x) := fun _ => iff_of_true rfl (Nat.zero_le _)
    exact ⟨base_count i _ e (by intro _ _ _ h; cases h),e⟩
  | @con Γ a r =>
    have e : SpineCount i (.con r : Tm Γ a) := fun _ => iff_of_true rfl (Nat.zero_le _)
    exact ⟨base_count i _ e (by intro _ _ _ h; cases h),e⟩
  | app f x ih ix =>
    have e : SpineCount i (.app f x) := by
      intro h
      cases h with
      | app g u =>
        simp only [code,safeAt,Bool.and_eq_true,below,Nat.max_le]
        exact and_congr (ih.2 g) (ix.1 u)
    exact ⟨base_count i _ e (by intro _ _ _ h; cases h),e⟩

theorem safety (i : Nat) (t : Tm Γ a) :
    Safe i a (nf t) ↔ visits i a (nf t) ≤ 1 := by
  obtain ⟨u,_,l,p⟩ := normal_exists t
  rw [← p]
  exact (count _ _).1 l

end Matching.Focus
