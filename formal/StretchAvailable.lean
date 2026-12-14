import StretchTypes

namespace Matching.StretchOps

open Callback

def room (Δ : Ctx) := (Δ.map extraSlots).sum

variable {Γ Δ : Ctx} {F : Frame} {A : Sig} {M : Nat} {a : Ty}

theorem count_le (Γ : Ctx) : count Γ ≤ Γ.length := by
  induction Γ with
  | nil => exact Nat.le_refl _
  | cons a Γ ih =>
    rw [step_count,List.length_cons]
    exact Nat.add_le_add ih (by cases a <;> simp [Ground.charge])

theorem available (F : Frame) (A : Sig) (l : ∀ a ∈ Δ, Extras F M a) (h : ∀ a ∈ Δ, Kind a) :
    ∃ Γ : Ctx, ∃ σ : Sub Γ Δ, Setup F M A σ ∧ Callback.Covers σ ∧ Γ.length ≤ room Δ := by
  induction Δ with
  | nil => exact ⟨[],empty,Setup.initial _ _ _,⟨(by intro _ x; cases x),Nat.zero_le _⟩⟩
  | cons a Δ ih =>
    obtain ⟨Γ,σ,p,c,b⟩ := ih (fun _ t => l _ (List.mem_cons_of_mem _ t))
      (fun _ t => h _ (List.mem_cons_of_mem _ t))
    have u := p.renamed (shift (a := a))
    have d := l _ List.mem_cons_self
    have q : Γ.length + extraSlots a ≤ room (a :: Δ) := by
      rw [room,List.map_cons,List.sum_cons,Nat.add_comm]
      exact Nat.add_le_add_left b _
    rcases h _ List.mem_cons_self with sm | ⟨i,r,m,rfl⟩
    · refine ⟨_,_,u.low (Plug.direct .vz) sm d.1,c.extend (fun j => ⟨j,rfl⟩),?_⟩
      rw [List.length_cons]
      exact Nat.le_trans (Nat.add_le_add_left (show 1 ≤ extraSlots a by unfold extraSlots; omega) _) q
    · obtain ⟨Θ,τ,v,w,g⟩ := add_signal .vz u d
      exact ⟨_,_,v,c.extend w,Nat.le_trans g q⟩

end Matching.StretchOps
