import StretchRecipe

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility
open Live (refs narrow width width_mono)
open TraceCut (Fits)

variable {Γ Δ : Ctx} {a b : Ty} {n r i : Nat}

theorem duplicate_eq (y : Var Γ (G i r)) (t : Tm Γ (O i)) :
    Conv (.app (diagonal y) t) (duplicate y t) := by
  apply converted
  intro e
  exact (eval_duplicate (extend (eval rigid e t) e) (.vs y) (.var .vz)).trans
    (eval_duplicate e y t).symm

theorem narrower {t : Tm Γ a} {v : Tm Δ b} (s : refs v ⊆ refs t) : width v ≤ width t :=
  (Live.unique v).length_le_of_subset (fun _ h => Live.mem.mpr (s (Live.mem.mp h)))

theorem spread_prefix (f : Tm Γ (Iter (O i) b r)) (t : Tm Γ (O i)) {c : Ty} {base : Tm Δ c}
    (h : Head f) (l : Long t) (v : narrow n f = true) (u : narrow n t = true)
    (a : refs f ⊆ refs base) (z : refs t ⊆ refs base) (q : width base ≤ n) :
    Head (feed f (fun _ => t)) ∧ narrow n (feed f (fun _ => t)) = true ∧
      refs (feed f (fun _ => t)) ⊆ refs base := by
  induction r with
  | zero => exact ⟨h,v,a⟩
  | succ r ih =>
    have s : refs (.app f t) ⊆ refs base := by
      rw (config := { transparency := .default }) [Live.refs.eq_4]
      intro _ j
      exact (List.mem_append.mp j).elim (fun m => a m) (fun m => z m)
    exact ih (.app f t) (.app h l) ((Bool.and_eq_true _ _).mpr
      ⟨decide_eq_true (Nat.le_trans (narrower s) q),(Bool.and_eq_true _ _).mpr ⟨v,u⟩⟩) s

end Matching.StretchOps
