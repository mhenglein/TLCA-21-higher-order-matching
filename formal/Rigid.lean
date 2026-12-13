import Weight
import Stress

namespace Matching

open Visibility

def Flexible (P : Problem) (r : Nat → Nat) :=
  ∀ a ∈ P.unknowns, LongOK r a

def countAll (r : Nat → Nat) : Fees := ⟨fun _ => 1,r⟩

def rigidBound (P : Problem) (r : Nat → Nat) := budget P (countAll r)

variable {P : Problem} {r : Nat → Nat}

theorem countAll_arity (r : Nat → Nat) (a : Ty) :
    arity (countAll r) a = a.arity := by
  induction a <;> simp_all [arity,Ty.arity,countAll]

theorem countAll_gate (r : Nat → Nat) (a : Ty) (q : Bool) :
    allowed (countAll r) q a ↔ LongOK.gate r q a := by
  induction a generalizing q with
  | atom => cases q <;> exact Iff.rfl
  | arr a b ha hb =>
    cases q <;> simp only [allowed,LongOK.gate,ha,hb,countAll_arity] <;> exact Iff.rfl

theorem countAll_height (r : Nat → Nat) {Γ : Ctx} {a : Ty} (t : Tm Γ a) :
    cost (countAll r) t = height t := by
  induction t <;> simp_all [cost,height,countAll]

theorem flexible_covers (h : Flexible P r) (s : Solvable P) :
    HasHeight P (rigidBound P r) := by
  obtain ⟨σ,e,g⟩ := budget_covers (r := countAll r)
    (fun a m => (countAll_gate r a true).mpr (h a m)) s
  refine ⟨σ,e,?_⟩
  intro a x
  obtain ⟨l,u,d⟩ := g x
  rw [countAll_height] at d
  exact ⟨l,u,d⟩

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
