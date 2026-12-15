import TwoCalls

namespace Matching.Focus.Branches
open Examples

theorem outer (i : Nat) (x y : Tm Γ A) :
    atApp i (.app (.con 5 : Tm Γ Pair) x) y = none := by
  simp only [atApp]
  split
  · next h => have v := Ty.atom.inj h; subst i; rfl
  · rfl

theorem skip (i : Nat) (h : 0 ≠ i) (b : Ty) (r s : Nat) :
    pass i (task b r s) = task b r s := by
  change problem (reduce i (left b) (target r s)) _ = _
  have e : (simplify i (left b)).out = left b := by
    have z : A ≠ .atom i := fun p => h (Ty.atom.inj p)
    unfold left join
    rw [simplify,outer]
    simp only [simplify,atApp,dite_eq_right z,send,nested,ren,shift]
    rfl
  rw [reduce,e,ite_self]
  rfl

theorem stable (i : Nat) (b : Ty) (r s : Nat) :
    pass i (problem (plain b) (target r s)) = problem (plain b) (target r s) := by
  change problem (reduce i (plain b) (target r s)) _ = _
  have e : (simplify i (plain b)).out = plain b := by
    have n : D b 0 ≠ H b 0 := by
      intro h
      have t := congrArg Ty.order h
      simp only [Ty.order] at t
      omega
    by_cases hi : 0 = i
    · subst i
      simp only [plain,join,simplify,atApp,once,direct,atLambda,extract,dite_eq_right n]
      rfl
    have z : A ≠ .atom i := fun p => hi (Ty.atom.inj p)
    unfold plain join
    rw [simplify,outer]
    simp only [simplify,atApp,dite_eq_right z,once,direct]
    rfl
  rw [reduce,e,ite_self]
  rfl

theorem ready (b : Ty) (r s : Nat) :
    prepare (task b r s) = problem (plain b) (target r s) := by
  have st (l : List Nat) : run (problem (plain b) (target r s)) l =
      problem (plain b) (target r s) := by
    induction l with
    | nil => rfl
    | cons j js ih => rw [run,stable]; exact ih
  have main (l : List Nat) (m : 0 ∈ l) :
      run (task b r s) l = problem (plain b) (target r s) := by
    induction l with
    | nil => cases m
    | cons i is ih =>
      rw [run]
      by_cases h : 0 = i
      · subst i; rw [simplified,st]
      · rw [skip _ h]; exact ih ((List.mem_cons.mp m).resolve_left h)
  apply main
  apply List.mem_eraseDups.mpr
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  exact ⟨Ask b,List.mem_flatMap.mpr ⟨Ask b,List.mem_cons_self,Ty.mem_pieces _⟩,rfl⟩

end Matching.Focus.Branches
