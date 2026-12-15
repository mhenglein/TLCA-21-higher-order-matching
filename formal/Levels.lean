import Counting
import Rank

namespace Matching.Counting

open Examples Interpolation

/-- Recursive maximum arity as in Definition 2, including domains. -/
def maxArity : Ty → Nat
  | .atom _ => 0
  | a ⇒ b => max (b.arity + 1) (max (maxArity a) (maxArity b))

abbrev V := (Y ⇒ A) ⇒ A

theorem dimensions : V.order = 7 ∧ maxArity V = 1 := by decide

/-- Each non-leaf in this family has one argument. A variable in a leading
    lambda block has level 1. One introduced in the argument of a variable
    at level j has level j+1. Return binder IDs of the level-three occurrences. -/
def third : Code → Nat → Nat → (Nat → Nat) → List Nat
  | .lam u, d, q, e => third u (d+1) q (fun i => if i = d then q else e i)
  | .app _ (.var i) u, d, _, e =>
    let tail := third u d (e i + 1) e
    if e i = 3 then i :: tail else tail
  | _, _, _, _ => []

def line : Nat → Nat → Code
  | 0, _ => .con 0
  | n+1, d => .app R (.var 1) (.lam (.app A (.var d) (line n (d+1))))

theorem line_code (n j : Nat) {Γ : Ctx} (ρ : Ren (stack j) Γ)
    (m : (ρ (mainVar j)).level = 1) :
    code (ren ρ (chain n j)) = line n Γ.length := by
  induction n generalizing j Γ with
  | zero => rfl
  | succ n ih =>
    have h : ((rlift (b := D) ρ) (mainVar (j+1))).level = 1 := m
    have q := ih (j+1) (rlift ρ) h
    change Code.app R (.var (ρ (mainVar j)).level)
      (.lam (.app A (.var Γ.length) (code (ren (rlift ρ) (chain n (j+1)))))) = _
    rw [m]
    exact congrArg (fun u => Code.app R (.var 1) (.lam (.app A (.var Γ.length) u))) q

theorem packed_code (n : Nat) :
    code (packed n) = .lam (.app Y (.var 0) (.lam (line n 2))) := by
  have h := line_code n 0 (rlift (b := H) (shift (a := Y ⇒ A) (Γ := []))) rfl
  exact congrArg (fun c => Code.lam (.app Y (.var 0) (.lam c))) h

theorem walk (n d q : Nat) (e : Nat → Nat) (x : e 1 = 2) (h : 1 < d) :
    third (line n d) d q e = List.range' d n := by
  induction n generalizing d e q with
  | zero => rfl
  | succ n ih =>
    let env := fun i => if i = d then 3 else e i
    have y : env 1 = 2 := by simp [env,Nat.ne_of_lt h,x]
    have step := ih (d+1) 4 env y (by omega)
    rw [line,third]
    simp only [x, Nat.reduceAdd, Nat.reduceEqDiff, ite_false, ite_true, third, List.range'_succ]
    exact congrArg (List.cons d) step

def ids (t : Tm [] V) := third (code t) 0 1 (fun _ => 0)

theorem forced_ids (n : Nat) (t : Tm [] V)
    (h : Canonical [Y] A t ∧ Interpolates (tests n) t) :
    ids t = List.range' 2 n := by
  rw [(unique n t).mp h]
  unfold ids
  refine (congrArg (fun u => third u 0 1 (fun _ => 0)) (packed_code n)).trans ?_
  exact walk n 2 2 (fun i => if i = 1 then 2 else if i = 0 then 1 else 0) rfl (by decide)

/-- At m = 1 and j = 3 there are (k+1) m^j occurrences but no repeated
    binder at this level. This tests a raw-path reading of the counting step,
    without a noncontribution hypothesis. -/
theorem count_test (k : Nat) :
    (∃ t, Canonical [Y] A t ∧ Interpolates (tests (k+1)) t) ∧
    ∀ t, Canonical [Y] A t ∧ Interpolates (tests (k+1)) t →
      (ids t).length = (k+1) * (maxArity V)^3 ∧ (ids t).Nodup := by
  refine ⟨⟨_,(unique _ _).mpr rfl⟩,?_⟩
  intro t h
  rw [forced_ids _ t h,dimensions.2,List.length_range']
  exact ⟨by simp,List.nodup_range'⟩

end Matching.Counting
