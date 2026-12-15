import Star

/-! Testing fixed calls. One seed and one changed state suffice for all sizes. -/
namespace Matching.Star

open Rows CallDemand

variable {F : Frame} {K : Sig} {d m : Nat} {a b : Ty}
  {h : 2 ≤ d} {fit : m+1 ≤ d} {x y : F.Value a}

/-- A call on a column only needs constant inside arguments. -/
theorem test {v : Point m → F.Value b}
    (p : Der K F.interp d (world F K h fit a x y) b v true)
    {q : Query F b} (u : Valid F K h b q) :
    Der K F.interp d (world F K h fit a x y) (.atom b.result)
      (fun j => CallHead.ground F b (v j) q) true := by
  induction b with
  | atom => exact p
  | arr b t _ ih => exact ih (application p (supply (.fixed u.1))) u.2

variable {H : F.Value (a ⇒ b ⇒ b)} {z v : F.Value b}

def stage {X : Type} (z v : X) (t : Nat) (j : Point m) :=
  if 0 < j.val ∧ j.val ≤ t then v else z

theorem drive (p : Inside F K h (a ⇒ b ⇒ b) H) (s : Inside F K h b z)
    (same : H x z = z) (hold : H x v = v) (move : H y z = v)
    (t : Nat) (le : t ≤ m) :
    Der K F.interp d (world F K h fit a x y) b (stage z v t) true := by
  induction t with
  | zero =>
    have eq : stage (m := m) z v 0 = fun _ => z := by
      funext j
      exact ite_eq_right (by omega)
    rw [eq]
    exact supply (.fixed s)
  | succ t ih =>
    have eq : stage (m := m) z v (t+1) =
        fun j => H (switch x y (t+1) j) (stage z v t j) := by
      funext j
      unfold stage switch
      split <;> split <;> split <;> first | omega | exact same.symm | exact hold.symm | exact move.symm
    rw [eq]
    exact application (application (supply (.fixed p)) (supply (.change (Nat.succ_pos t) le)))
      (ih (by omega))

theorem repeated (p : Inside F K h (a ⇒ b ⇒ b) H) (s : Inside F K h b z)
    (same : H x z = z) (hold : H x v = v) (move : H y z = v)
    {q : Query F b} (u : Valid F K h b q) {c : Code}
    (flips : ¬ (ask F b z q = some c ↔ ask F b v q = some c)) :
    ∃ w, Witness F K h fit a x y b.result (CallCode.slot F b q) c w := by
  refine ⟨_,test (drive p s same hold move m (Nat.le_refl _)) u,?_⟩
  intro j hj
  rw [CallHead.at_slot,CallHead.at_slot]
  have e : stage z v m j = v := ite_eq_left ⟨hj,by omega⟩
  have r : stage z v m (0 : Point m) = z := ite_eq_right (by simp)
  rw [e,r]
  exact flips

end Matching.Star
