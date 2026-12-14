import StretchSupply

namespace Matching.StretchOps

open Callback

variable {Γ Δ Θ : Ctx} {a : Ty} {F : Frame} {A : Sig} {M i m : Nat}
  {σ : Sub Γ Δ} {t : Tm Δ (H i m)}

def allMasks (m : Nat) := subsets (List.finRange m)

theorem masks (v : Plug t) (p : Setup F M A σ) (l : Scale F M (G i m)) (ss : List (Word m)) :
    ∃ Θ : Ctx, ∃ τ : Sub Θ Δ, Setup F M A τ ∧ Keeps σ τ ∧ Θ.length = Γ.length + ss.length ∧
      ∀ s ∈ ss, ∃ x : Var Θ (G i m), τ x = mask t s := by
  induction ss with
  | nil => exact ⟨Γ,σ,p,fun x => ⟨x,rfl⟩,rfl,by intro _ m; cases m⟩
  | cons s ss ih =>
    obtain ⟨Θ,τ,g,k,b,h⟩ := ih
    refine ⟨_,push (mask t s) τ,g.low (Plug.masked v s) (gate_order _ _) l,?_,?_,?_⟩
    · intro _ x
      obtain ⟨z,e⟩ := k x
      exact ⟨.vs z,e⟩
    · rw [List.length_cons,List.length_cons,b];rfl
    · intro w e
      rcases List.mem_cons.mp e with rfl | w'
      · exact ⟨.vz,rfl⟩
      · obtain ⟨x,d⟩ := h _ w'
        exact ⟨.vs x,d⟩

theorem panel (v : Plug t) (p : Setup F M A σ) (l : Scale F M (G i m)) :
    ∃ Θ : Ctx, ∃ τ : Sub Θ Δ, Setup F M A τ ∧ Keeps σ τ ∧
      Θ.length = Γ.length + (allMasks m).length ∧ ∃ g, Supplies τ t g := by
  obtain ⟨Ω,τ,f,w,b,q⟩ := masks v p l (allMasks m)
  have u (s : Word m) : ∃ x : Var Ω (G i m), τ x = mask t (canon s) :=
    q _ (contains_filter _ _)
  let g : Panel Ω i m := fun s => Classical.choose (u s)
  refine ⟨Ω,τ,f,w,b,g,?_⟩
  intro s e
  have z : τ (g s) = mask t (canon s) := Classical.choose_spec (u s)
  exact (congrArg (fun v => gate (i := i) (m := m) (value false e v)) z).trans
    (Eq.trans (render _ _ _) (gates_canon _ _))

end Matching.StretchOps
