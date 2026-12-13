import Refold

namespace Matching.Ground

variable {P : Problem} {n : Nat} {Γ : Ctx}

def Affordable (P : Problem) (n : Nat) := ∃ σ, Solves P σ ∧
  ∀ {a} (i : Var P.unknowns a), Long (σ i) ∧ Uses P.alphabet (σ i) ∧ expense (σ i) ≤ n

theorem each (σ : Sub Γ []) (ctx : Γ ⊆ P.palette)
    (h : ∀ {a} (i : Var Γ a), Long (σ i) ∧ Uses P.alphabet (σ i) ∧ expense (σ i) ≤ n) :
    ∃ τ : Sub Γ [], Good P.alphabet (limit P n) τ ∧
      ∀ {a} (i : Var Γ a), Agree (frame P.rhs) (σ i) (τ i) := by
  induction Γ with
  | nil =>
    refine ⟨empty,?_,?_⟩ <;> intro _ i <;> cases i
  | cons a Γ ih =>
    have c : Γ ⊆ P.palette := fun _ m => ctx (List.mem_cons_of_mem _ m)
    obtain ⟨τ,g,q⟩ := ih (fun i => σ (.vs i)) c (fun i => h (.vs i))
    obtain ⟨l,u,d⟩ := h .vz
    have z := (binder_menu (n := height (σ .vz)) (σ .vz) u (by simp) (by simp)).1
      l (ctx List.mem_cons_self)
    obtain ⟨v,gv,p⟩ := repack _ l u z d
    refine ⟨push v τ,?_,?_⟩
    · intro t i
      cases i with
      | vz => exact gv
      | vs i => exact g i
    · intro t i
      cases i with
      | vz => exact p
      | vs i => exact q i

theorem within (h : Affordable P n) : Within P (limit P n) := by
  obtain ⟨σ,s,g⟩ := h
  have m : P.unknowns ⊆ P.palette := fun a z =>
    List.mem_flatMap.mpr ⟨a,List.mem_append_left _ z,a.mem_pieces⟩
  obtain ⟨τ,u,q⟩ := each σ m g
  exact ⟨τ,replace s q,u⟩

/-- Only the number of nested binders of arrow type remains to be bounded. -/
theorem expense_decision (cost : Problem → Nat)
    (h : ∀ P, Solvable P → Affordable P (cost P)) (P : Problem) :
    search P (limit P (cost P)) = true ↔ Solvable P :=
  ⟨search_sound,fun s => search_iff.mpr (within (h P s))⟩

end Matching.Ground
