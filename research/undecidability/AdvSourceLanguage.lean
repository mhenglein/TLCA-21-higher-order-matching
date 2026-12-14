import AdvQueueMachine

/-! Regular expressions over the four queue instructions. Acceptance
by an expression and feasibility on a queue are separate conditions. -/
namespace Matching.Adversary.Source

open Queue (Machine Runs acceptsQueue)
variable {m n : Nat} {X Y : Type}

inductive Action where
  | put (x : Bool)
  | get (x : Bool)
  deriving DecidableEq, Repr

abbrev Log := List Action

inductive Many (p : Log → Prop) : Log → Prop where
  | nil : Many p []
  | cons {x y} : p x → Many p y → Many p (x ++ y)

inductive Rx where
  | fail
  | unit
  | letter (a : Action)
  | plus (p q : Rx)
  | seq (p q : Rx)
  | star (p : Rx)
  deriving DecidableEq, Repr

def matchesLog : Rx → Log → Prop
  | .fail, _ => False
  | .unit, w => w = []
  | .letter a, w => w = [a]
  | .plus p q, w => matchesLog p w ∨ matchesLog q w
  | .seq p q, w => ∃ x y, w = x ++ y ∧ matchesLog p x ∧ matchesLog q y
  | .star p, w => Many (matchesLog p) w

def transit (M : Machine m) (s : Fin m) : Action → Fin m
  | .put b => M.put s b
  | .get b => M.get s b

def drive (M : Machine m) : Fin m → Log → Fin m
  | s, [] => s
  | s, a :: l => drive M (transit M s a) l

def accepts (M : Machine m) (w : Log) := M.final (drive M M.start w) = true

structure Controller where
  size : Nat
  machine : Machine size

def Recognizes (P : Controller) (p : Rx) := ∀ w, accepts P.machine w ↔ matchesLog p w

end Matching.Adversary.Source
