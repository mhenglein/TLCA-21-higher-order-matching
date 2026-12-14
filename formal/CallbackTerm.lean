import CallbackSums

/-! The masks form a finite set. Their enumeration is only used
in the existence proof of a narrow solution. -/
namespace Matching.Callback

def subsets : List α → List (List α)
  | [] => [[]]
  | x :: xs => subsets xs ++ (subsets xs).map (x :: ·)

theorem contains_filter (w : List α) (p : α → Bool) : w.filter p ∈ subsets w := by
  induction w with
  | nil => exact List.mem_cons_self
  | cons x w ih =>
    rw [List.filter_cons,subsets]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_append_left _ ih

def canon (s : Word m) := (List.finRange m).filter (fun j => decide (j ∈ s))

theorem gates_canon (y : Host m) (s : Word m) : gates y (canon s) = gates y s := by
  funext z
  apply congrArg y
  funext j
  simp [canon]

def Keeps (σ : Sub Γ Δ) (τ : Sub Θ Δ) :=
  ∀ {a} (x : Var Γ a), ∃ z : Var Θ a, τ z = σ x

variable {Γ Δ Θ : Ctx} {M i m : Nat} {σ : Sub Γ Δ} {a : Ty}

theorem add_masks (y : Var Δ (H i m)) (p : Setup M σ) (ss : List (Word m)) :
    ∃ Θ : Ctx, ∃ τ : Sub Θ Δ, Setup M τ ∧ Keeps σ τ ∧
      ∀ s ∈ ss, ∃ x : Var Θ (G i m), τ x = selector y s := by
  induction ss with
  | nil => exact ⟨Γ,σ,p,fun x => ⟨x,rfl⟩,by intro _ t; cases t⟩
  | cons s ss ih =>
    obtain ⟨Θ,τ,g,k,h⟩ := ih
    refine ⟨_,push (selector y s) τ,g.low (.select y s _ (fun e => selector_value e _ _))
      (gate_order _ _) (gate_limited _ _ _),?_,?_⟩
    · intro b x
      obtain ⟨z,e⟩ := k x
      exact ⟨.vs z,e⟩
    · intro t u
      rcases List.mem_cons.mp u with rfl | v
      · exact ⟨.vz,rfl⟩
      · obtain ⟨x,e⟩ := h _ v
        exact ⟨.vs x,e⟩

theorem add_panel (y : Var Δ (H i m)) (p : Setup M σ) :
    ∃ Θ : Ctx, ∃ τ : Sub Θ Δ, Setup M τ ∧ Keeps σ τ ∧ ∃ g, Gives τ y g := by
  obtain ⟨Ω,τ,f,w,q⟩ := add_masks y p (subsets (List.finRange m))
  have u (s : Word m) : ∃ x : Var Ω (G i m), τ x = selector y (canon s) :=
    q _ (contains_filter _ _)
  let g : Panel Ω i m := fun s => Classical.choose (u s)
  refine ⟨Ω,τ,f,w,g,?_⟩
  intro s e
  have z : τ (g s) = selector y (canon s) := Classical.choose_spec (u s)
  exact (congrArg (fun v => gate (i := i) (m := m) (value false e v)) z).trans
    (Eq.trans (selector_value e y (canon s)) (gates_canon _ _))

end Matching.Callback
