import Expense
import Rigid

/-! A decision for every unknown through order four. For the more general
    criterion a ranking is supplied, and only function binders cost one. -/
namespace Matching
open Visibility Ground

def countFunctions (r : Nat → Nat) : Fees := ⟨charge,r⟩

def FunctionRank (P : Problem) (r : Nat → Nat) :=
  ∀ a ∈ P.unknowns, allowed (countFunctions r) true a

def solveFunctions (P : Problem) (r : Nat → Nat) :=
  search P (limit P (budget P (countFunctions r)))

variable {P : Problem} {r : Nat → Nat}

theorem count_expense (r : Nat → Nat) {Γ : Ctx} {a : Ty} (t : Tm Γ a) :
    cost (countFunctions r) t = expense t := by
  induction t <;> simp_all [cost,expense,countFunctions]

theorem functions_cover (h : FunctionRank P r) (s : Solvable P) :
    Affordable P (budget P (countFunctions r)) := by
  obtain ⟨σ,e,g⟩ := budget_covers h s
  refine ⟨σ,e,?_⟩
  intro a x
  obtain ⟨l,u,d⟩ := g x
  rw [count_expense] at d
  exact ⟨l,u,d⟩

theorem solveFunctions_iff (h : FunctionRank P r) :
    solveFunctions P r = true ↔ Solvable P :=
  ⟨search_sound,fun s => search_iff.mpr (within (functions_cover h s))⟩

theorem free_first (a : Ty) (h : a.order ≤ 1) : charge a = 0 := by
  cases a with
  | atom => rfl
  | arr a b =>
    have p : a.order + 1 ≤ 1 := (Nat.max_le.mp h).1
    have u := a.pos
    omega

theorem free_second (a : Ty) (h : a.order ≤ 2) :
    arity (countFunctions r) a = 0 := by
  induction a with
  | atom => rfl
  | arr a b _ ih =>
    obtain ⟨p,q⟩ := Nat.max_le.mp h
    have z := free_first a (by omega)
    rw [arity,ih q]
    exact Nat.zero_add _ |>.trans z

theorem fourth_rank (a : Ty) :
    (a.order ≤ 4 → allowed (countFunctions (fun _ => 0)) true a) ∧
    (a.order ≤ 3 → allowed (countFunctions (fun _ => 0)) false a) := by
  induction a with
  | atom => exact ⟨fun _ => trivial,fun _ => trivial⟩
  | arr a b ha hb =>
    simp only [Ty.order,Nat.max_le]
    constructor
    · rintro ⟨p,q⟩
      exact ⟨ha.2 (by omega),hb.1 q⟩
    · rintro ⟨p,q⟩
      have h := free_second (r := fun _ => 0) a (by omega)
      exact ⟨by rw [h]; exact Nat.le_refl _,ha.1 (by omega),hb.2 q⟩

def solveFourth (P : Problem) := solveFunctions P (fun _ => 0)

theorem solveFourth_iff (h : ∀ a ∈ P.unknowns, a.order ≤ 4) :
    solveFourth P = true ↔ Solvable P :=
  solveFunctions_iff (r := fun _ => 0) (fun a m => (fourth_rank a).1 (h a m))

namespace Examples

theorem loop_decided : solveFourth loopProblem = true := by
  apply (solveFourth_iff _).mpr loop_yes
  intro a m
  have e : a = X ⇒ A := List.mem_singleton.mp m
  rw [e]; decide

abbrev FifthType := (X ⇒ A) ⇒ A
def fifthProblem : Problem := ⟨[FifthType],FifthType,.var .vz,.lam (.con 0)⟩

theorem fifth_outside (r : Nat → Nat) : ¬ FunctionRank fifthProblem r := by
  intro h
  have k : allowed (countFunctions r) true FifthType := h _ List.mem_cons_self
  have fail : 1 + r 0 ≤ r 0 := k.1.1
  omega

theorem fifth_yes : FifthType.order = 5 ∧ Solvable fifthProblem :=
  ⟨rfl,push (.lam (.con 0)) empty,Conv.refl _⟩

end Examples
end Matching
