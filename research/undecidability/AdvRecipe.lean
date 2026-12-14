import AdvGateForce

/-! First-order arithmetic expressions for the body of each supplied
operation. The same expressions will run on levels, counters and syntax. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

structure Algebra (D X : Type) where
  unit : X
  double : X
  mul : X → X → X
  left : (D → X) → X
  right : (D → X) → X
  child : D × D → X → X

inductive Recipe (D : Type) where
  | seed
  | unit
  | double
  | mul (p q : Recipe D)
  | left (f : D → Recipe D)
  | right (f : D → Recipe D)
  | child (i : D × D) (p : Recipe D)

def use (a : Algebra D X) (x : X) : Recipe D → X
  | .seed => x
  | .unit => a.unit
  | .double => a.double
  | .mul p q => a.mul (use a x p) (use a x q)
  | .left f => a.left (fun i => use a x (f i))
  | .right f => a.right (fun i => use a x (f i))
  | .child i p => a.child i (use a x p)

structure Related (r : X → Y → Prop) (a : Algebra D X) (b : Algebra D Y) : Prop where
  unit : r a.unit b.unit
  double : r a.double b.double
  mul : ∀ {x y u v}, r x u → r y v → r (a.mul x y) (b.mul u v)
  left : ∀ {x y}, (∀ i, r (x i) (y i)) → r (a.left x) (b.left y)
  right : ∀ {x y}, (∀ i, r (x i) (y i)) → r (a.right x) (b.right y)
  child : ∀ i {x y}, r x y → r (a.child i x) (b.child i y)

theorem Related.use {r : X → Y → Prop} {a : Algebra D X} {b : Algebra D Y}
    (h : Related r a b) {x y} (k : r x y) (p : Recipe D) :
    r (use a x p) (use b y p) := by
  induction p with
  | seed => exact k
  | unit => exact h.unit
  | double => exact h.double
  | mul _ _ l t => exact h.mul l t
  | left _ l => exact h.left l
  | right _ l => exact h.right l
  | child i _ t => exact h.child i t

def chain (x : Recipe D) : List (D × D) → Recipe D
  | [] => x
  | i :: l => .child i (chain x l)

def all : List (D × D) → Recipe D
  | [] => .unit
  | i :: l => .mul (.child i .seed) (all l)

def cell : Option (Bool → D × D) → Recipe D
  | none => .unit
  | some f => .child (f true) (.child (f false) .seed)

variable [DecidableEq D]

def outside (f : (D → Recipe D) → Recipe D) (c : D) :=
  f (fun i => if i = c then .unit else .double)

def both (f : (D → Recipe D) → Recipe D) (c : D) :=
  f (fun i => if i = c then outside f c else .unit)

def finish (B : Board D) : Mode D → Recipe D
  | .high | .low => .seed
  | .kill => .unit
  | .mix => .left (fun _ => .seed)
  | .same c => .mul .seed (outside .left c)
  | .group c => .mul .seed (both .left c)
  | .game i => .left (fun j => if (B.game i).accept j then .seed else .unit)

def visit (B : Board D) (P : Palette D) (a : Act) : Mode D → Recipe D
  | .high | .low | .kill => .child (B.ghost,B.ghost) .seed
  | .mix => .left (fun _ => .right (fun _ => chain .seed P.pairs))
  | .same c =>
      .mul (.mul .seed (.mul (outside .left c) (outside .right c))) (.child (c,c) .seed)
  | .group c =>
      .mul (.mul .seed (.mul (both .left c) (both .right c))) (all P.pairs)
  | .game b => .left (fun i => .right (fun j => cell ((B.game b).next a i j)))

end Matching.Adversary.Arena.Code
