import AdvProbeView

/-! Four possibilities for a unary computation on the three levels.
When a value is already above one it need not stay at the same level. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}

abbrev Wire := Level → Level
def off : Wire := fun _ => one
def boost : Wire
  | .one => one
  | .two | .big => big

def times (f g : Wire) : Wire := fun x => (f x).mul (g x)
def plus (f g : Wire) : Wire := fun x => (f x).add (g x)

inductive Shape : Wire → Prop where
  | blank : Shape off
  | direct : Shape id
  | raised : Shape boost
  | hot {f : Wire} : (∀ x, f x ≠ one) → Shape f

def Fix (f : Wire) := f one = one ∧ f two = two
def Open (f : Wire) := f two ≠ one
def Live (f : Wire) := f one = one ∧ Open f

variable {f g : Wire} {x y : Level}

theorem mul_cold (x y : Level) : x.mul y = one ↔ x = one ∧ y = one := by
  cases x <;> cases y <;> decide

theorem add_hot (x y : Level) : x.add y ≠ one := by cases x <;> cases y <;> decide

theorem boost_hot (p : x ≠ one) : boost x ≠ one := by
  cases x <;> first | contradiction | decide

theorem shape_fixed (x : Level) : Shape (fun _ => x) := by
  cases x with
  | one => exact .blank
  | two | big => exact .hot fun _ => by decide

theorem shape_plus (f g) : Shape (plus f g) := .hot fun _ => add_hot _ _

theorem shape_equal (s : Shape f) (e : g = f) : Shape g := e.symm ▸ s

theorem Shape.times (a : Shape f) (b : Shape g) : Shape (times f g) := by
  cases a with
  | hot k => exact .hot fun x p => k x ((mul_cold _ _).mp p).1
  | _ =>
    cases b with
    | hot k => exact .hot fun x p => k x ((mul_cold _ _).mp p).2
    | _ =>
      first
      | (apply shape_equal .blank; funext x; cases x <;> rfl)
      | (apply shape_equal .direct; funext x; cases x <;> rfl)
      | (apply shape_equal .raised; funext x; cases x <;> rfl)

theorem Shape.comp (a : Shape f) (b : Shape g) : Shape (f ∘ g) := by
  cases a with
  | blank => exact .blank
  | direct => exact b
  | hot k => exact .hot fun _ => k _
  | raised =>
    cases b with
    | blank => exact .blank
    | direct => exact .raised
    | hot k => exact .hot fun _ => boost_hot (k _)
    | raised =>
      have e : boost ∘ boost = boost := by funext x; cases x <;> rfl
      rw [e]
      exact .raised

theorem Fix.live (a : Fix f) : Live f := ⟨a.1,by rw [Open,a.2]; decide⟩

theorem Shape.fixed (s : Shape f) (h : Fix f) : f = id := by
  cases s with
  | blank | raised => cases h.2
  | direct => rfl
  | hot k => exact (k _ h.1).elim

theorem Shape.shut (s : Shape f) (h : ¬Open f) : f = off := by
  cases s with
  | blank => rfl
  | direct | raised => exact (h (by unfold Open; decide)).elim
  | hot k => exact (h (k _)).elim

theorem Shape.opens (s : Shape f) (p : Open f) (h : x ≠ one) : f x ≠ one := by
  cases s with
  | blank => exact (p rfl).elim
  | direct => exact h
  | raised => exact boost_hot h
  | hot k => exact k _

end Matching.Adversary.Arena.Paths
