import Weight
import Stress

namespace Matching

open Visibility

def Flexible (P : Problem) (r : Nat → Nat) :=
  ∀ a ∈ P.unknowns, LongOK r a

def rigidBound (P : Problem) (r : Nat → Nat) :=
  (heads (nf P.rhs) + 1) * largest P r

variable {P : Problem} {r : Nat → Nat}

theorem flexible_covers (h : Flexible P r) (s : Solvable P) :
    HasHeight P (rigidBound P r) := by
  obtain ⟨n,hit⟩ := (eventually P).mp s
  obtain ⟨σ,e,g⟩ := search_iff.mp hit
  obtain ⟨k,le,z⟩ := layer_solution e (fun i => (g i).1)
  refine ⟨_,z,?_⟩
  intro a x
  obtain ⟨l,u,_⟩ := g x
  have m : a ∈ P.palette := List.mem_flatMap.mpr
    ⟨a,List.mem_append_left _ x.mem,a.mem_pieces⟩
  have ctx : RoleOK P r closedRoles := ⟨by simp,by intro b i; cases i⟩
  obtain ⟨lo,gu,d⟩ := (prune_weight P r k (σ x) closedRoles ctx u 0).1 l m false
    (fun _ => h a x.mem) (Nat.zero_le _)
  refine ⟨lo,gu,Nat.le_trans d ?_⟩
  unfold rigidBound
  rw [Nat.sub_zero,Nat.succ_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ le) (weight_le r m)

def solveFlexible (P : Problem) (r : Nat → Nat) := solveHeight P (rigidBound P r)

theorem solveFlexible_iff (h : Flexible P r) : solveFlexible P r = true ↔ Solvable P :=
  ⟨solveIn_sound,fun s => (height_iff _ _).mpr (flexible_covers h s)⟩

def solveThird (P : Problem) := solveFlexible P (fun _ => 0)

/-- No restriction on the order of the constants, the target or the input syntax. -/
theorem solveThird_iff (h : ∀ a ∈ P.unknowns, a.order ≤ 3) :
    solveThird P = true ↔ Solvable P :=
  solveFlexible_iff (r := fun _ => 0) (fun a m => (low_rank _).1 (h a m))

namespace Examples

def rigidProblem : Problem :=
  ⟨[A],A,.var .vz,.app (.con 9 : Tm [] X) (.lam (.var .vz))⟩

theorem old_rank_fails (r : Nat → Nat) : ¬ Ranked rigidProblem r := by
  intro h
  have k : HeadOK r X := h.2 (X,9) (by decide)
  have fail : 1 + r 0 ≤ r 0 := k.1
  omega

theorem rigid_example : heads (nf rigidProblem.rhs) = 2 ∧
    search rigidProblem 2 = false ∧ search rigidProblem 3 = true ∧
    solveThird rigidProblem = true := by
  have ok : ∀ a ∈ rigidProblem.unknowns, a.order ≤ 3 := by
    intro a m
    have e : a = A := List.mem_singleton.mp m
    rw [e]; decide
  have e : search rigidProblem 3 = true := by decide
  exact ⟨rfl,by decide,e,(solveThird_iff ok).mpr (search_sound e)⟩

theorem still_outside (r : Nat → Nat) : ¬ Flexible loopProblem r := by
  intro h
  have k : LongOK r (X ⇒ A) := h _ List.mem_cons_self
  have fail : 1 + r 0 ≤ r 0 := k.1.1
  omega

end Examples
end Matching
