import TraceCutSuite

/-! A sufficient width theorem for matching conditional on
realization on the ordered lists. No bound for those lists
is assumed in the other direction of the search. -/
namespace Matching.TraceCut

variable {Γ : Ctx} {P : Problem} {F : Frame} {n : Nat}

theorem many (l : ∀ a ∈ Γ, minimum a ≤ n)
    (h : ∀ a ∈ Γ, Bound F a n) (σ : Sub Γ []) (v : ∀ {a} (i : Var Γ a), Long (σ i)) :
    ∃ τ : Sub Γ [], Live.AllLong τ n ∧ ∀ {a} (i : Var Γ a),
      Positive.Preserves F a [] (F.denote (σ i)) (F.denote (τ i)) := by
  induction Γ with
  | nil => exact ⟨empty,(by intro _ i; cases i),by intro _ i; cases i⟩
  | cons a Γ ih =>
    obtain ⟨τ,q,p⟩ := ih (fun b m => l b (List.mem_cons_of_mem _ m))
      (fun b m => h b (List.mem_cons_of_mem _ m)) (fun i => σ (.vs i)) (fun i => v (.vs i))
    obtain ⟨u,c,k⟩ := one (l _ List.mem_cons_self) (h _ List.mem_cons_self) _ (v .vz)
    refine ⟨push u τ,?_,?_⟩
    · intro _ x
      cases x with
      | vz => exact c
      | vs i => exact q i
    · intro _ x
      cases x with
      | vz => exact k
      | vs i => exact p i

theorem sufficient (l : ∀ a ∈ P.unknowns, minimum a ≤ n)
    (h : ∀ a ∈ P.unknowns, Bound (frame P.rhs) a n) (s : Solvable P) :
    Live.ExistsWidth P n := by
  obtain ⟨_,yes⟩ := (eventually P).mp s
  obtain ⟨σ,e,g⟩ := search_iff.mp yes
  obtain ⟨τ,w,p⟩ := many l h σ (fun i => (g i).1)
  exact ⟨τ,Positive.replace e p,w⟩

theorem decision (l : ∀ a ∈ P.unknowns, minimum a ≤ n)
    (h : ∀ a ∈ P.unknowns, Bound (frame P.rhs) a n) :
    Live.solve P n = true ↔ Solvable P :=
  (Live.exact_width P n).trans ⟨fun ⟨σ,s,_⟩ => ⟨σ,s⟩,sufficient l h⟩

end Matching.TraceCut
