import Rank
import Examples

namespace Matching.Examples

/-- Both atom carriers in the finite observation model are the same table
    type. The identity functions in both directions are semantic witnesses
    that cannot both be implemented. -/
def fake : Assignment (frame mismatch.rhs).Base [B ⇒ A, A ⇒ B] :=
  extend (D := (frame mismatch.rhs).Base) (Γ := [A ⇒ B]) (a := B ⇒ A) (fun x => x)
    (extend (D := (frame mismatch.rhs).Base) (Γ := []) (a := A ⇒ B) (fun x => x) (fun i => nomatch i))

theorem semantic_false_positive : possible mismatch = true ∧ ¬ Solvable mismatch :=
  ⟨possible_iff.mpr ⟨fake,rfl⟩,mismatch_no⟩

/-- A family using fresh atoms at successive orders. -/
def tower : Nat → Ty
  | 0 => A
  | n+1 => tower n ⇒ .atom (n+1)

theorem tower_order (n : Nat) : (tower n).order = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tower,Ty.order,ih]

theorem tower_result (n : Nat) : (tower n).result = n := by cases n <;> rfl
theorem tower_arity (n : Nat) : (tower n).arity ≤ 1 := by
  cases n <;> simp [tower,Ty.arity,A]

theorem tower_ok (n : Nat) : LongOK id (tower n) ∧ HeadOK id (tower n) := by
  induction n with
  | zero => exact ⟨trivial,trivial⟩
  | succ n ih =>
    have p : (tower n).arity + (tower n).result ≤ n+1 := by
      rw [tower_result]
      have h := tower_arity n
      omega
    exact ⟨⟨ih.2,trivial⟩,⟨p,ih.1,trivial⟩⟩

def family (n : Nat) : Problem := ⟨[tower n],tower n,.var .vz,.con 1⟩

theorem family_decision (n : Nat) : solveRanked (family n) id = true ↔
    Solvable (family n) := by
  apply solveRanked_iff
  constructor
  · intro a h
    have : a = tower n := List.mem_singleton.mp h
    exact this.symm ▸ (tower_ok n).1
  · intro p h
    have : p = (tower n, 1) := List.mem_singleton.mp h
    rw [this]
    exact (tower_ok n).2

/-- At order four a head can introduce another binder of the same result
    atom. No ranking of that atom alone can pay for this step. -/
def loopProblem : Problem := ⟨[X ⇒ A], X ⇒ A,.var .vz,.lam (.con 0)⟩

theorem unrankable (r : Nat → Nat) : ¬ Ranked loopProblem r := by
  intro h
  have k : LongOK r (X ⇒ A) := h.1 _ List.mem_cons_self
  have fail : 1 + r 0 ≤ r 0 := k.1.1
  omega

theorem loop_yes : Solvable loopProblem := by
  exact ⟨push (.lam (.con 0)) empty,Conv.refl _⟩

end Matching.Examples
