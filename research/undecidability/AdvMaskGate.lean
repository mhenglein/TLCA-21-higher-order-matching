import AdvGateLocal

/-! Register masks can vary by row. No mask can itself satisfy
the final tests, since it shuts off at LOW. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {q : Demand D n} {f g : Wires D n}

variable [DecidableEq D]

def bit : Mode D → D → D → Bool
  | .high, _, _ | .kill, _, _ => true
  | .low, _, _ => false
  | .mix, i, j | .game _, i, j => decide (j = i)
  | .same c, _, j => decide (j = c)
  | .group c, i, j => decide ((i = c) ↔ (j = c))

def pick (b : Bool) : Wire := if b then id else off

def mask (i : Name n) (c : D) : Wires D n :=
  fun w => pick (bit w.mode (w.slots i) c)

theorem pick_shape (b) : Shape (pick b) := by
  cases b
  · exact .blank
  · exact .direct

theorem pick_live {b} : Live (pick b) → b = true := by
  cases b with
  | false => exact fun h => (h.2 rfl).elim
  | true => exact fun _ => rfl

theorem pick_open {b} (h : b = true) : Open (pick b) := by
  subst b
  exact id_fix.live.2

theorem single_bit {m : Mode D} (p : Single m) (i j : D) :
    bit m i j = true ↔ j = i := by
  cases p <;> simp [bit]

theorem gate_mask (B : Board D) (i : Name n) (c : D) : Gate B (mask i c) := by
  constructor
  · exact fun _ => pick_shape _
  · intro r t k p
    apply pick_open
    have b := pick_live p
    cases k with
    | low | high => rfl
    | negative => cases b
    | @group m s j u v a =>
      have e : c = u i := (single_bit s _ _).mp b
      change bit (.group j) (v i) c = true
      rw [bit,decide_eq_true_eq,e]
      exact (a _).symm
    | same j =>
      have e : c = j := (single_bit .mix _ _).mp b
      change bit (.same j) _ c = true
      simp [bit,e]
  · intro q p
    exact (fixed_never one (p.yes .low)).elim

structure Palette (D : Type) where
  all : List D
  full : ∀ i, i ∈ all
  triple : Triple D

def Palette.pairs (P : Palette D) := P.all.flatMap fun i => P.all.map fun j => (i,j)

omit [DecidableEq D] in
theorem Palette.covers (P : Palette D) (p : D × D) : p ∈ P.pairs := by
  rcases p with ⟨a,b⟩
  exact List.mem_flatMap.mpr ⟨a,P.full a,List.mem_map.mpr ⟨b,P.full b,rfl⟩⟩

def canonical (m : Nat) : Palette (Fin (m+3)) where
  all := List.finRange _
  full i := List.mem_finRange i
  triple := subsetTriple m

end Matching.Adversary.Arena.Paths
