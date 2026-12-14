import SideWalk

namespace Matching.Side

open Visit (size Minimum Fixed Valid)
open TraceCut (Trial)
open Matching.Callback (Matches Batch)
open StretchOps (Keep Succeeds count obs)
open Saturation (Form)

open Visibility (heads)
open Visit (cost)

variable {Γ : Ctx} {i r n : Nat} {A : Sig}
  {t : Tm Γ (.atom i)} {X : Batch Γ (.atom i)}

theorem Edits.each (h : Edits A r n true t X) (p : Trial Γ) :
    ∃ L : List Nat, L.length ≤ heads (nf (sub p.give t)) ∧
      ∀ j, j ∉ L → Conv (sub p.give t) (sub p.give (X (some j))) := by
  obtain ⟨L,d,q⟩ := h.good _ (Static.start p r) p.ctx.length
  have e (m : Visibility.Mode) :
      obs (fun _ => p.actual) X m p.ctx.length = nf (sub p.give (X m)) := (p.normal _).symm
  change L.length + 0 ≤ heads (obs (fun _ => p.actual) X none p.ctx.length) at d
  rw [e,h.same] at d
  refine ⟨L,d,fun j m => conv_iff.mpr ?_⟩
  have w := (e none).symm.trans ((q j m).symm.trans (e (some j)))
  rwa [h.same] at w

theorem Edits.payable (h : Edits A r n true t X) (ps : List (Trial Γ)) :
    ∃ L : List Nat, L.length ≤ cost ps t ∧ ∀ j, j ∉ L → Matches ps t (X (some j)) := by
  induction ps with
  | nil => exact ⟨[],Nat.le_refl _,by intro _ _ _ m; cases m⟩
  | cons p ps ih =>
    obtain ⟨L,l,y⟩ := h.each p
    obtain ⟨B,b,z⟩ := ih
    refine ⟨L ++ B,?_,?_⟩
    · rw [List.length_append]
      exact Nat.add_le_add l b
    · intro j m a v
      rcases List.mem_cons.mp v with rfl|u
      · exact y _ (fun h => m (List.mem_append_left _ h))
      · exact z _ (fun h => m (List.mem_append_right _ h)) _ u

end Matching.Side
