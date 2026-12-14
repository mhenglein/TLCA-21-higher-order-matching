import AdvBuildRecipe

/-! Both types of recipe are computed from the finite board. -/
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

def scanPairs (s : I → Raw) (d : I → Nat) :=
  foldInput s (fun i (j : Both (d i)) => pairCode j) (fun _ => @id Raw)

theorem bChain (h : Control s c) (b : Builds s z) (t : Table s (width c) u') :
    Builds s (fun i =>
      (palette (c i)).pairs.foldr (fun j v => app (u' i j) v) (z i)) := by
  have src := Builds.input (scanPairs s (width c))
  let r := fun j : Σ i, Raw × Both (width c i) => j.1
  exact (bPairs (controlWidth h)).foldr (B := fun _ => Raw) (fun _ => id) z
    (fun i j v => app (u' i j) v) b
    (bApp (t r src.left (fun j => j.2.2) src.right.right) src.right.left)

theorem bAll (h : Control s c) (k : Num s k') (b : Builds s z) (t : Table s (width c) u') :
    Builds s (fun i => (palette (c i)).pairs.foldr
      (fun j v => multR (k' i) (app (u' i j) (z i)) v) (unitR (k' i))) := by
  have src := Builds.input (scanPairs s (width c))
  let r := fun j : Σ i, Raw × Both (width c i) => j.1
  have q := t r src.left (fun j => j.2.2) src.right.right
  exact (bPairs (controlWidth h)).foldr (B := fun _ => Raw) (fun _ => id)
    (fun i => unitR (k' i))
    (fun i j v => multR (k' i) (app (u' i j) (z i)) v) (bUnit k)
    (bMult (k.pull r src.left) (bApp q (b.along r src.left)) src.right.left)

theorem bFinish (h : Control s c) (k : Num s k') (l : Builds s f)
    (b : Builds s z) (w : ModeOK s (width c) mode) (r : I → Raw)
    (u : ∀ i, Both (width c i) → Raw) :
    Builds s (fun i => use (opsR (k' i) (f i) (r i) (u i)) (z i)
      (Arena.Code.finish (arena (c i)) (mode i))) := by
  have n := controlWidth h
  cases w with
  | high | low => exact b
  | kill => exact bUnit k
  | mix =>
    exact bSupply n l (q := fun i _ => z i) (fun a v _ _ => b.along a v)
  | same p =>
    refine (bMult k b (bOutside n k l p)).congr ?_
    intro i
    exact congrArg (multR (k' i) (z i))
      (use_outside _ _ _ _ _ .left (f i) (fun _ => rfl)).symm
  | group p =>
    refine (bMult k b (bBoth n k l p)).congr ?_
    intro i
    exact congrArg (multR (k' i) (z i))
      (use_both _ _ _ _ _ .left (f i) (fun _ => rfl)).symm
  | game v =>
    let test := fun i y => ((arena (c i)).game v).accept y
    refine bSupply n l (q := fun i j => use (opsR (k' i) (f i) (r i) (u i)) (z i)
      (if test i j then .seed else .unit)) ?_
    intro J e a env j p
    have q := bAccept (c := fun t => c (a t)) (h.along a env) p v
    refine (q.cond (b.along a env) (bUnit (k.pull a env))).congr ?_
    intro i
    dsimp only [test]
    split <;> rfl

end Matching.Adversary.Run.Print
