import VisitPath

namespace Matching.Visit

open Profile
open Saturation (Form)

variable {Γ Δ Ω : Ctx} {ρ : Ren Γ Δ} {ss : List (Host Γ)}
  {p : Labels Ω} {σ : Sub Ω Δ} {η : Ren Δ Ω}

theorem exists_board (ρ : Ren Γ Δ) (ss : List (Host Γ)) :
    ∃ (Ω : Ctx) (p : Labels Ω) (σ : Sub Ω Δ) (η : Ren Δ Ω), Board ρ ss p σ η := by
  induction ss with
  | nil => exact ⟨Δ,fun _ => .keep,vars,fun j => j,fun _ => rfl,fun _ => rfl,by simp⟩
  | cons s ss ih =>
    obtain ⟨Ω,p,σ,η,b⟩ := ih
    refine ⟨s.ty :: Ω,add p (.drop s.i s.k),push (ren ρ s.op) σ,fun j => .vs (η j),
      b.normal,b.original,?_⟩
    intro u e
    rcases List.mem_cons.mp e with rfl | g
    · exact ⟨.vz,rfl,rfl⟩
    · obtain ⟨j,a,h⟩ := b.listed _ g
      exact ⟨.vs j,a,h⟩

theorem Board.undo (h : Board ρ ss p σ η) (t : Tm Δ a) :
    sub σ (ren η t) = t := by
  rw [sub_ren]
  have e : (fun a (j : Var Δ a) => σ (η j)) = @vars Δ :=
    funext fun _ => funext fun j => h.original j
  rw [e,sub_id]

theorem Board.untouched (h : Board ρ ss p σ η) (t : Tm Δ a) (m : Mask) (d : Nat) :
    sub σ (change m p d (ren η t)) = t := by
  induction t generalizing Ω d with
  | var j => rw [ren,change,h.normal,emit,sub,h.original]
  | con => rfl
  | app f x ih iu => rw [ren,change,sub,ih h,iu h]
  | lam t ih => rw [ren,change,sub,ih (h.enter _)]

end Matching.Visit
