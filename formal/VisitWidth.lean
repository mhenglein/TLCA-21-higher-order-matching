import VisitBudget

namespace Matching.Visit

def Applies (P : Problem) (d : Nat) := ∀ a ∈ P.unknowns, Restarts P a d

variable {Γ : Ctx} {a : Ty} {P : Problem} {d : Nat}

theorem many (p : Applies P d) (c : Γ ⊆ P.unknowns) (σ : Sub Γ [])
    (g : ∀ {a} (i : Var Γ a), Long (σ i) ∧ Uses P.alphabet (σ i)) :
    ∃ τ : Sub Γ [], Live.AllLong τ (budget P d) ∧ ∀ {a} (i : Var Γ a),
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

/-- Conditional on a bound for restarts on one maximum path per
ordered group, with no fixed order or arity in the reduction. -/
theorem width (p : Applies P d) (s : Solvable P) : Live.ExistsWidth P (budget P d) := by
  obtain ⟨_,yes⟩ := (eventually P).mp s
  obtain ⟨σ,e,g⟩ := search_iff.mp yes
  obtain ⟨τ,w,h⟩ := many p (fun _ m => m) σ (fun j => ⟨(g j).1,(g j).2.1⟩)
  exact ⟨τ,Positive.replace e h,w⟩

def solve (P : Problem) (d : Nat) := Live.solve P (budget P d)

theorem solve_iff (p : Applies P d) : solve P d = true ↔ Solvable P :=
  (Live.exact_width P _).trans ⟨fun ⟨σ,s,_⟩ => ⟨σ,s⟩,width p⟩

end Matching.Visit
