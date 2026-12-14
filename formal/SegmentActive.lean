import SegmentSites

namespace Matching.Segment

open Matching.Examples (A)
open Loft.Limit (D J S K Y)
open Profile (Mask Keeps full enable left)

variable {Γ Δ Ξ : Ctx} {a : Ty} {n j : Nat}

open Live (active refs width narrow)

theorem outer {W : Tm Γ a} (b : Ty) (p : j ∈ refs W) :
    j ∈ refs (ren (shift : Ren Γ (b :: Γ)) W) := by
  let σ : Sub Γ (b :: Γ) := fun i => .var (.vs i)
  have v : Ground.Simple σ := fun i => .inl ⟨.vs i,rfl⟩
  have m : Live.Moves σ id := fun i => ⟨.vs i,rfl,rfl⟩
  have q := (Live.change_refs W (j := j) v m).mpr ⟨j,p,rfl⟩
  rw [← sub_id (ren shift W),sub_ren]
  exact q

theorem carry_refs (W : Tm Γ J) (j : Nat) :
    j = Γ.length ∨ j ∈ refs W → j ∈ refs (carry W) := by
  intro t
  have b : j ≤ Γ.length := t.elim (fun e => Nat.le_of_eq e)
    (fun r => Nat.le_of_lt (Live.in_scope r))
  simp only [carry,refs,List.mem_append,List.mem_singleton,List.mem_filter,Var.level,
    decide_eq_true_eq,List.length_cons]
  exact ⟨t.imp_right (fun x => ⟨.inr (.inr (.inr (outer _ (outer _ (outer _ x))))),by omega⟩),
    by omega⟩

theorem end_refs (W : Tm Γ J) (j : Nat) :
    j = Γ.length ∨ j ∈ refs W → j ∈ refs (endAt W) := by
  intro t
  have b : j ≤ Γ.length := t.elim (fun e => Nat.le_of_eq e)
    (fun r => Nat.le_of_lt (Live.in_scope r))
  simp only [endAt,refs,List.mem_append,List.mem_singleton,List.mem_filter,Var.level,
    decide_eq_true_eq,List.length_cons]
  exact t.imp_right (fun x => ⟨.inr ⟨.inr (.inr (outer _ (outer _ (outer _ x)))),by omega⟩,
    by omega⟩)

theorem grows {W : Tm Γ J} {a : Ty} {X : Tm (S :: Γ) a}
    (r : ∀ j, j = Γ.length ∨ j ∈ refs W → j ∈ refs X) :
    width W + 1 ≤ width X := by
  have f : Γ.length ∉ active W :=
    fun h => Nat.lt_irrefl _ (Live.in_scope (Live.mem.mp h))
  have s : Γ.length :: active W ⊆ active X := by
    intro j h
    exact Live.mem.mpr (r _ ((List.mem_cons.mp h).imp_right Live.mem.mp))
  exact (List.nodup_cons.mpr ⟨f,Live.unique W⟩).length_le_of_subset s

end Matching.Segment
