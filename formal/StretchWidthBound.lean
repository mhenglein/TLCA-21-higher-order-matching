import StretchBudget

namespace Matching.StretchOps

open Callback
variable {Γ : Ctx} {a : Ty} {P : Problem}

theorem many (p : Applies P) (c : Γ ⊆ P.unknowns) (σ : Sub Γ [])
    (g : ∀ {a} (i : Var Γ a), Long (σ i) ∧ Uses P.alphabet (σ i)) :
    ∃ τ : Sub Γ [], Live.AllLong τ (budget P) ∧ ∀ {a} (i : Var Γ a),
      Positive.Preserves (frame P.rhs) a []
        ((frame P.rhs).denote (σ i)) ((frame P.rhs).denote (τ i)) := by
  induction Γ with
  | nil => exact ⟨empty,(by intro _ j; cases j),by intro _ j; cases j⟩
  | cons a Γ ih =>
    obtain ⟨τ,h,k⟩ := ih (fun _ t => c (List.mem_cons_of_mem _ t))
      (fun j => σ (.vs j)) (fun j => g (.vs j))
    have m : a ∈ P.unknowns := c List.mem_cons_self
    obtain ⟨w,l,q⟩ := one m (p _ m) (g .vz).1 (g .vz).2
    refine ⟨push w τ,?_,?_⟩
    · intro b i
      cases i with
      | vz => exact l
      | vs i => exact h i
    · intro b i
      cases i with
      | vz => exact q
      | vs i => exact k i

/-- Sufficient width for several callbacks per parameter, each
receiving one operation of arbitrary positive ground arity.
The number of atoms, target height, reentry and the order of
rigid heads are unrestricted. -/
theorem width (p : Applies P) (s : Solvable P) : Live.ExistsWidth P (budget P) := by
  obtain ⟨_,yes⟩ := (eventually P).mp s
  obtain ⟨σ,e,g⟩ := search_iff.mp yes
  obtain ⟨τ,w,h⟩ := many p (fun _ m => m) σ (fun j => ⟨(g j).1,(g j).2.1⟩)
  exact ⟨τ,Positive.replace e h,w⟩

def solve (P : Problem) := Live.solve P (budget P)

theorem solve_iff (p : Applies P) : solve P = true ↔ Solvable P :=
  (Live.exact_width P _).trans ⟨fun ⟨σ,s,_⟩ => ⟨σ,s⟩,width p⟩

end Matching.StretchOps
