import SideBound

namespace Matching.Side

open StretchOps (maximum count)
open TraceCut (params)

def rank (P : Problem) := max 1 (peak (P.palette.map Ty.order))

def guard (P : Problem) :=
  P.unknowns.all (check false) && P.alphabet.all (fun e => slots e.1)

def amount (P : Problem) (a : Ty) :=
  limit (frame P.rhs) (maximum P) (rank P) (count (params a []))

def restarts (P : Problem) := peak (P.unknowns.map (amount P))

variable {P : Problem} {a : Ty}

theorem one (P : Problem) : 1 ≤ rank P := Nat.le_max_left _ _

theorem ranked (h : a ∈ P.palette) : a.order ≤ rank P :=
  Nat.le_trans (le_peak (List.mem_map.mpr ⟨a,h,rfl⟩)) (Nat.le_max_right _ _)

theorem unknown (m : a ∈ P.unknowns) : a ∈ P.palette :=
  List.mem_flatMap.mpr ⟨a,List.mem_append_left _ m,a.mem_pieces⟩

theorem scope (h : guard P = true) (m : a ∈ P.unknowns) :
    Scope P.alphabet (rank P) (params a []) := by
  obtain ⟨v,w⟩ := (Bool.and_eq_true _ _).mp h
  have e : check false a = true := List.all_eq_true.mp v a m
  have q : Scope P.alphabet (rank P) [] := by
    refine ⟨(by intro _ i; cases i),?_⟩
    intro t j p
    rcases p with y|⟨_,rfl,_⟩
    · have u : t ∈ P.palette := List.mem_flatMap.mpr
        ⟨t,List.mem_append_right _ (List.mem_map.mpr ⟨(t,j),y,rfl⟩),t.mem_pieces⟩
      exact ⟨ranked u,List.all_eq_true.mp w _ y⟩
    · exact ⟨one _,rfl⟩
  have start {Γ : Ctx} (u : Scope P.alphabet (rank P) Γ) {t : Ty} (g : t ∈ P.palette)
      (c : check false t = true) : Scope P.alphabet (rank P) (params t Γ) := by
    induction t generalizing Γ with
    | atom => exact u
    | arr a b _ ih =>
      obtain ⟨p,s⟩ := palette_closed g
      obtain ⟨_,k,l⟩ := check_arr.mp c
      exact ih (u.fresh (ranked p) k) s l
  exact start q (unknown m) e

end Matching.Side
