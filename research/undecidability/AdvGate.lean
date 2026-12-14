import AdvWireFactors

/-! A gate is a family of unary computations. The comparisons do not
require an input that is already hot to transfer between positive rows. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}

abbrev Demand (D : Type) (n : Nat) := Bool → Env D n → Prop
abbrev Wires (D : Type) (n : Nat) := Row D n → Wire
def constant (x : D) : Env D n := fun _ => x
def hi (B : Board D) : Row D n := ⟨.high,constant B.ghost⟩
def lo (B : Board D) : Row D n := ⟨.low,constant B.ghost⟩
def kill (B : Board D) : Row D n := ⟨.kill,constant B.ghost⟩
def mix (u : Env D n) : Row D n := ⟨.mix,u⟩
def game (b : Bool) (u : Env D n) : Row D n := ⟨.game b,u⟩
def same (c : D) : Row D n := ⟨.same c,constant c⟩
def group (c : D) (u : Env D n) : Row D n := ⟨.group c,u⟩

inductive Neg : Row D n → Prop where
  | same (c : D) : Neg (same c)
  | group (c : D) (u : Env D n) : Neg (group c u)

inductive Single : Mode D → Prop where
  | mix : Single .mix
  | game (b : Bool) : Single (.game b)

inductive Hit (B : Board D) (q : Demand D n) : Row D n → Prop where
  | high : Hit B q (hi B)
  | low : Hit B q (lo B)
  | mix (u : Env D n) : Hit B q (mix u)
  | game (i : Bool) (u : Env D n) : q i u → Hit B q (game i u)

def Winning (B : Board D) (q : Demand D n) :=
  ∃ p : Plan n, ∀ i u, q i u → plays (B.game i) p u

structure Pass (B : Board D) (q : Demand D n) (f : Wires D n) : Prop where
  yes : ∀ {r}, Hit B q r → Fix (f r)
  no : ∀ {r}, Neg r → f r one = one
  close : f (kill B) two = one

inductive Compare (B : Board D) : Row D n → Row D n → Prop where
  | negative {r} (p : Neg r) : Compare B (lo B) r
  | low : Compare B (lo B) (hi B)
  | high {m : Mode D} (s : Single m) (u : Env D n) :
      Compare B ⟨m,u⟩ (hi B)
  | group {m : Mode D} (s : Single m) (c : D) (u v : Env D n)
      (a : ∀ i, u i = c ↔ v i = c) : Compare B ⟨m,u⟩ (group c v)
  | same (c : D) : Compare B (mix (constant c)) (same c)

structure Gate (B : Board D) (f : Wires D n) : Prop where
  shape : ∀ r, Shape (f r)
  transmit : ∀ {r t}, Compare B r t → Live (f r) → Open (f t)
  force : ∀ q, Pass B q f → Winning B q

variable {B : Board D} {q : Demand D n} {f g : Wires D n}

theorem Gate.top (p : Gate B f) {r} (a : Hit B q r) (h : Live (f r)) :
    Open (f (hi B)) := by
  cases a with
  | high => exact h.2
  | low => exact p.transmit .low h
  | mix u => exact p.transmit (.high .mix u) h
  | game i u _ => exact p.transmit (.high (.game i) u) h

theorem gate_fixed (B : Board D) (x : Level) : Gate (n := n) B (fun _ _ => x) :=
  ⟨fun _ => shape_fixed x,fun _ h => h.2,
    fun _ h => (fixed_never x (h.yes .high)).elim⟩

theorem gate_id (B : Board D) : Gate (n := n) B (fun _ => id) :=
  ⟨fun _ => .direct,fun _ h => h.2,fun _ h => by cases h.close⟩

theorem gate_add (B : Board D) (f g : Wires D n) : Gate B (fun r => plus (f r) (g r)) :=
  ⟨fun _ => shape_plus _ _,
    fun _ _ => add_hot _ _,fun _ h => (add_hot _ _ (h.yes .high).1).elim⟩

end Matching.Adversary.Arena.Paths
