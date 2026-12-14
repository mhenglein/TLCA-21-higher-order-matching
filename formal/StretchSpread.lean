import StretchShift

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility
open Live (refs narrow width)
open TraceCut (Fits)

variable {Γ Δ : Ctx} {a b : Ty} {i n j r : Nat} {σ : Sub Γ Δ}
  {f : Tm Γ (a ⇒ b)} {g : Tm Δ (a ⇒ b)} {t : Tm Γ a} {u : Tm Δ a}

theorem Front.step (p : Front n f g) (v : Fits n u) (s : refs u ⊆ refs t)
    (q : narrow n (.app f t) = true) :
    ∃ w, Conv (.app g u) w ∧ Front n (.app f t) w := by
  have less : refs u ⊆ refs (.app f t) := by
    rw [refs]
    exact fun _ m => List.mem_append_right _ (s m)
  cases p with
  | head h l z =>
    have sub : refs (.app g u) ⊆ refs (.app f t) := by
      rw [refs,refs]
      intro _ m
      exact List.mem_append.mpr ((List.mem_append.mp m).imp (fun k => z k) (fun k => s k))
    exact ⟨_,.refl _,.head (.app h v.1) ((Bool.and_eq_true _ _).mpr
      ⟨decide_eq_true (Nat.le_trans (narrower sub) (Live.root q)),
        (Bool.and_eq_true _ _).mpr ⟨l,v.2⟩⟩) sub⟩
  | @diag i r f y z =>
    have sub : refs (.var y) ⊆ refs (.app f t) := by
      rw [refs]
      intro _ m
      exact List.mem_append_left _ ((List.mem_singleton.mp m).symm ▸ z)
    have init := decide_eq_true (Nat.le_trans (narrower sub) (Live.root q))
    obtain ⟨h,r,b⟩ := spread_prefix (.var y) u (.var _) v.1 init v.2 sub less (Live.root q)
    exact ⟨_,duplicate_eq y u,.head h r b⟩

theorem Front.base {t : Tm Γ (O i)} {u : Tm Δ (O i)} (p : Front n t u) :
    Fits n u ∧ refs u ⊆ refs t := by
  cases p with
  | head h q s => exact ⟨⟨.base h,q⟩,s⟩

theorem lambda_refs {c : Ty} {t : Tm (a :: Γ) b} {u : Tm (c :: Δ) b}
    (p : Γ.length = Δ.length) (s : refs u ⊆ refs t) :
    refs (.lam u) ⊆ refs (.lam t) := by
  rw [refs,refs,p]
  intro _ m
  exact List.mem_filter.mpr ⟨s (List.mem_filter.mp m).1,(List.mem_filter.mp m).2⟩

end Matching.StretchOps
