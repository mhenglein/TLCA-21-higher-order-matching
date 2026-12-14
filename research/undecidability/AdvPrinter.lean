import AdvBuildTrials

/-! One finite program prints exactly the serialized matching instance
for each finite controller, including types and both sides of the equation. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}
variable {c : I → Controller}
variable {x y : Channel (width c)} {u' : ∀ i, Both (width c i) → Raw}
open Colours (Hue)
variable {z : I → Raw} {mode : Modes (width c)}
open Probe.Level (one two)
variable {r : Rows c}

def packR (k : Nat) (x y : Raw) :=
  app (app (closed (consOp (a := Target)) k) x) y

def emptyR (k : Nat) := lam (Target ⇒ Ans ⇒ Ans) (lam Ans (name (k+1)))

theorem raw_bundle (f : X → Tm Γ Target) (l : List X) (e : Names Γ) :
    raw (bundle f l) e k = l.foldr (fun j v => packR k (raw (f j) e k) v) (emptyR k) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (packR k (raw (f i) e k)) ih

theorem bPack (k : Nat) (a : Builds s f) (b : Builds s g) :
    Builds s (fun i => packR k (f i) (g i)) :=
  bApp (bApp (Builds.const _ _) a) b

abbrev testEnv (s : I → Raw) (c : I → Controller) :=
  foldInput s (fun i => testR (c i)) (fun _ => @id Raw)

theorem bLeft {l : ∀ i, List (CaseOf (c i))} (v : Suite s c l) :
    Builds s (fun i => raw (bundle (leftTest (arena (c i)) (palette (c i))) (l i)) (env 0) 1) := by
  have src := Builds.input (testEnv s c)
  have q := v.foldr (B := fun _ => Raw) (fun _ => id) (fun _ => emptyR 1)
    (fun i j a => packR 1 (raw (leftTest (arena (c i)) (palette (c i)) j) (env 0) 1) a)
    (Builds.const _ _) (bPack 1 src.right.right.left src.right.left)
  exact q.congr (fun _ => (raw_bundle _ _ _).symm)

theorem bRight {l : ∀ i, List (CaseOf (c i))} (v : Suite s c l) :
    Builds s (fun i => closed (bundle rightTest (l i)) 0) := by
  have src := Builds.input (testEnv s c)
  have q := v.foldr (B := fun _ => Raw) (fun _ => id) (fun _ => emptyR 0)
    (fun _ j a => packR 0 (closed (rightTest j) 0) a)
    (Builds.const _ _) (bPack 0 src.right.right.right src.right.left)
  exact q.congr (fun _ => (raw_bundle _ _ _).symm)

theorem bInstance (h : Control s c) :
    Builds s (fun i => encode (instanceOf (c i).machine)) := by
  have names := (bUnknown (controlWidth h)).node (Builds.const _ nil)
  have suite := bTrials h
  exact names.node ((Builds.const _ (ty (Bundle Target))).node
    ((bLeft suite).node (bRight suite)))

theorem printer : ∃ p : Prog, ∀ c : Controller,
    Maps p (controllerCode c) (encode (instanceOf c.machine)) :=
  bInstance (c := id) (Builds.input controllerCode)

end Matching.Adversary.Run.Print
