import TraceCutConverse

/-! The universal first-visit condition is equivalent to
a separate condition on each column and to closure of all
positive bit tests under independent mixing. -/
namespace Matching.TraceCut

open Cellular (run)
open Choice (left right)

variable {Γ : Ctx} {i : Nat} {ps : List (Trial Γ)}

def compare (g : Gate Γ i) : Tm (Twins Γ i) (.atom i) :=
  let read := feedGate (Δ := Twins Γ i) g (fun j => .vs (right Γ j))
  feedGate g (fun j => .vs (left Γ j))
    (read (.var .vz) (.con 0)) (read (.con 0) (.var .vz))

theorem same_side {g : Gate Γ i} {p q : Trial Γ} {a b : Bool}
    (u : Takes g p a) (v : Takes g q b) : run (compare g) (duo i p q) = (a == b) := by
  have l : run (feedGate g (fun j => .vs (right Γ j)) (.var .vz) (.con 0))
      (duo i p q) = b :=
    (fed g q (fun j => .vs (right Γ j)) (duo i p q) (fun j => zip_right _ _ j)
      (.var .vz) (.con 0) (b := true) rfl rfl).trans
      ((exclusive v _).trans (by cases b <;> rfl))
  have r : run (feedGate g (fun j => .vs (right Γ j)) (.con 0) (.var .vz))
      (duo i p q) = (!b) :=
    (fed g q (fun j => .vs (right Γ j)) (duo i p q) (fun j => zip_right _ _ j)
      (.con 0) (.var .vz) (b := false) rfl rfl).trans
      ((exclusive v _).trans (by cases b <;> rfl))
  exact (fed g p (fun j => .vs (left Γ j)) (duo i p q) (fun j => zip_left _ _ j) _ _ l r).trans (exclusive u b)

theorem diagonal (h : Closed i ps) : United i ps := by
  rintro g m y ⟨⟨p,a,e⟩,q,b,d⟩
  have z := h (compare g) _ _ (crossed a b)
    (fun r l => (same_side (y r l) (y r l)).trans BEq.rfl)
  rw [same_side (y p a) (y q b),e,d] at z
  cases z

theorem factor : United i ps ↔ Single i ps := by
  refine ⟨single,fun h => ?_⟩
  by_cases e : ps = []
  · subst ps
    rintro _ _ _ ⟨⟨_,p,_⟩,_⟩
    cases p
  exact diagonal (mixed h e)

theorem independent (v : ps ≠ []) : Ordered i ps ↔ Closed i ps :=
  characterize.symm.trans ⟨fun h => mixed (single h) v,diagonal⟩

end Matching.TraceCut
