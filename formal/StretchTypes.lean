import StretchAdd

namespace Matching.StretchOps

open Callback
open TraceCut (params)

def bag (a : Ty) :=
  a.pieces ++ ((G a.result a.arity).pieces ++ (H a.result a.arity).pieces)

def maximum (P : Problem) :=
  peak (((O 0) :: P.palette.flatMap bag).map (rate (frame P.rhs)))

variable {P : Problem} {Γ : Ctx} {a b : Ty}

theorem atomic (P : Problem) (i : Nat) : Scale (frame P.rhs) (maximum P) (O i) := by
  intro a m
  obtain rfl : a = O i := List.mem_singleton.mp m
  have h : rate (frame P.rhs) (O 0) ≤ maximum P :=
    le_peak (List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩)
  exact h

theorem extras (p : a ∈ P.palette) : Extras (frame P.rhs) (maximum P) a := by
  have g (b : Ty) (w : b ∈ bag a) : rate (frame P.rhs) b ≤ maximum P :=
    le_peak (List.mem_map.mpr ⟨b,List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨a,p,w⟩),rfl⟩)
  exact ⟨fun _ m => g _ (List.mem_append_left _ m),
    fun _ m => g _ (List.mem_append_right _ (List.mem_append_left _ m)),
    fun _ m => g _ (List.mem_append_right _ (List.mem_append_right _ m))⟩

theorem alphabet (P : Problem) : Alphabet (frame P.rhs) (maximum P) P.alphabet := by
  intro a j h
  rcases h with t | ⟨_,rfl,_⟩
  · exact (extras (P := P) (List.mem_flatMap.mpr
      ⟨a,List.mem_append_right _ (List.mem_map.mpr ⟨(a,j),t,rfl⟩),a.mem_pieces⟩)).1
  · exact atomic _ _

theorem parameter (m : a ∈ P.palette) (h : Γ ⊆ P.palette) : params a Γ ⊆ P.palette := by
  induction a generalizing Γ with
  | atom => exact h
  | arr a b _ ih =>
    obtain ⟨p,q⟩ := palette_closed m
    exact ih q (List.cons_subset.mpr ⟨p,h⟩)

end Matching.StretchOps
