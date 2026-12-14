import AdvGateTable

/-! Assemble the seven families of calibrations and game tests
at a step. The extra factor x in both negative modes is essential. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {P : Palette D} {q : Demand D n} {s t : Ports D n}
  {u : Wires D (n+2)} {a : Act} {j k : Name n}

def stepAt [DecidableEq D] (B : Board D) (P : Palette D) (a : Act) :
    Mode D → Port D → Port D → Children D → Wire
  | .high, _, _, w | .low, _, _, w | .kill, _, _, w => w (B.ghost,B.ghost)
  | .mix, x, y, w => allMix P x y w
  | .same c, x, y, w => verify (w (c,c)) (other c x two) (other c y two)
  | .group c, x, y, w => verify (product w P.pairs) (paired c x) (paired c y)
  | .game b, x, y, w => table (B.game b) a x y w

def children (u : Wires D (n+2)) (r : Row D n) : Children D := fun i => u (more r i)

def step [DecidableEq D] (B : Board D) (P : Palette D) (a : Act)
    (s t : Ports D n) (u : Wires D (n+2)) : Wires D n :=
  fun r => stepAt B P a r.mode (s r) (t r) (children u r)

theorem more_constant (m : Mode D) (x : D) :
    more (n := n) ⟨m,constant x⟩ (x,x) = ⟨m,constant x⟩ := by
  unfold more
  congr 1
  funext i
  rcases i with _|i
  · rfl
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

theorem split (x : Env D (n+2)) : ∃ v i, x = bind v i := by
  refine ⟨x ∘ older,(x (some 0),x (some 1)),?_⟩
  funext i
  rcases i with _|i
  · rfl
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

theorem child_shape (p : Gate B u) (r : Row D n) (i) : Shape (children u r i) :=
  p.shape _

variable [DecidableEq D]

theorem step_shape (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : Gate B u) (r : Row D n) : Shape (step B P a s t u r) := by
  rcases r with ⟨m,v⟩
  cases m with
  | high | low | kill => exact p.shape _
  | mix => exact mixed_shape b c (child_shape p _) _ _
  | same => exact verify_shape (p.shape _) _ _
  | group => exact verify_shape (product_shape (child_shape p _) _) _ _
  | game => exact table_shape b c (child_shape p _) _ _ _

theorem step_negative {r} (h : Neg r) : Open (step B P a s t u r) := by
  cases h <;> exact verify_open _ _ _

theorem step_canonical (m : Mode D) (e : m = .high ∨ m = .low ∨ m = .kill) :
    step B P a s t u ⟨m,constant B.ghost⟩ = u ⟨m,constant B.ghost⟩ := by
  have h := congrArg u (more_constant (n := n) m B.ghost)
  rcases e with rfl|rfl|rfl <;> exact h

theorem step_transmit (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : Gate B u) {r w : Row D n} (k : Compare B r w) (h : Live (step B P a s t u r)) :
    Open (step B P a s t u w) := by
  cases k with
  | negative e => exact step_negative e
  | group | same => exact verify_open _ _ _
  | low =>
    unfold hi
    rw [step_canonical _ (Or.inl rfl)]
    unfold lo at h
    rw [step_canonical _ (Or.inr (Or.inl rfl))] at h
    exact p.transmit .low h
  | @high m z v =>
    unfold hi
    rw [step_canonical _ (Or.inl rfl)]
    have t' : ∃ i, Live (children u ⟨m,v⟩ i) := by
      cases z with
      | mix => exact mixed_live b c (child_shape p _) h
      | game => exact table_live b c (child_shape p _) h
    obtain ⟨i,l⟩ := t'
    exact p.transmit (.high z (bind v i)) l

end Matching.Adversary.Arena.Paths
