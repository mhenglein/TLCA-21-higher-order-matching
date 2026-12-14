import StretchReplace

namespace Matching.StretchOps

open Callback

variable {Γ Δ : Ctx} {F : Frame} {A : Sig} {M i r m : Nat} {σ : Sub Γ Δ}

def extraSlots (a : Ty) := (allMasks a.arity).length + 3

def Kind (a : Ty) := a.order ≤ 3 ∨ ∃ i r m, a = Signal i (r+1) (m+1)

def Extras (F : Frame) (M : Nat) (a : Ty) := Scale F M a ∧
  Scale F M (G a.result a.arity) ∧ Scale F M (H a.result a.arity)

theorem signal_result (i r m : Nat) : (Signal i r m).result = i := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

theorem signal_arity (i r m : Nat) : (Signal i r m).arity = m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ ih

theorem add_signal (y : Var Δ (Signal i (r+1) (m+1)))
    (p : Setup F M A σ) (l : Extras F M (Signal i (r+1) (m+1))) :
    ∃ Θ : Ctx, ∃ τ : Sub Θ Δ, Setup F M A (push (.var y) τ) ∧ Keeps σ τ ∧
      (Signal i (r+1) (m+1) :: Θ).length ≤ Γ.length + extraSlots (Signal i (r+1) (m+1)) := by
  obtain ⟨s,u,v⟩ := l
  rw [signal_result,signal_arity] at u v
  obtain ⟨Ω,τ,h,k,c,g,q⟩ := panel (Plug.thin y) p u
  have z := h.bank (Plug.thin y) q v
  have d := z.low (Plug.project y) (gate_order _ _) s.split.1.split.1
  let ρ : Sub (G i (r+1) :: H i (m+1) :: Ω) Δ := push (projection y) (push (unary y) τ)
  have e : ρ .vz = projection y := rfl
  have f : ρ (.vs .vz) = unary y := rfl
  refine ⟨_,ρ,d.mark (Plug.direct y) s (signal_order _ _ _)
    (back_clean _ _ _) (safe_plan e f),?_,?_⟩
  · intro a x
    obtain ⟨j,b⟩ := k x
    exact ⟨.vs (.vs j),b⟩
  · unfold extraSlots
    rw [signal_arity]
    simp only [List.length_cons,c]
    omega

end Matching.StretchOps
