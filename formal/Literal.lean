import Leaf

/-! A direct test for one target constant. Ignore every argument and
    return the target serial at the correct result atom in each component. -/
namespace Matching.Focus

def literal (r : Nat) : Sub Γ [] := fun {a} _ => fixed [] a (.con r)

def constantTest (v : Tm Γ (.atom i)) (r : Nat) := check (sub (literal r) v) (.con r)

theorem all_fixed (v : Tm Γ (.atom i)) (r : Nat) (h : Solvable (problem v (.con r))) :
    Conv (sub (literal r) v) (.con r) := by
  induction Γ with
  | nil =>
    obtain ⟨σ,u⟩ := h
    rw [empty_unique (literal r) σ]
    exact u
  | cons a Γ ih =>
    have use : usable (.con r : Tm [] (.atom i)) (.con r : Tm [] (.atom a.result)) = true := by
      unfold usable mark
      by_cases e : i = a.result
      · subst i
        simp only [Ty.result,ite_true]
        change (true && matchesAt _ _ (some 0) 0 (.con r)) = true
        rw [matchesAt,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨rfl,rfl,rfl⟩
      · erw [ite_eq_right e]
        rfl
    obtain ⟨σ,u⟩ := h
    let x := fixed [] a (.con r)
    have witness : Solvable (problem (sub (single (sub empty x)) v) (.con r)) := by
      refine ⟨fun j => σ (.vs j),?_⟩
      change Conv (sub (fun j => σ (.vs j)) (sub (single (sub empty x)) v)) (.con r)
      erw [extend_tail]
      exact fix_first v _ _ use σ u
    have w := ih _ witness
    rw [extend_tail] at w
    have eq : @push Γ [] a x (literal r) = @literal (a :: Γ) r := by
      funext _ j
      cases j <;> rfl
    rw [eq] at w
    exact w

theorem constant_iff (v : Tm Γ (.atom i)) (r : Nat) :
    constantTest v r = true ↔ Solvable (problem v (.con r)) := by
  rw [constantTest,check_iff]
  exact ⟨fun h => ⟨literal r,h⟩,all_fixed v r⟩

end Matching.Focus
