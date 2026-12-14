import AdvBuildAction

/-! Pair the two terms of one test so both sides use the same traversal. -/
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
abbrev RowOf (c : Controller) := Arena.Row (Slot c.size) 1
abbrev CaseOf (c : Controller) := Trial (Slot c.size)
abbrev Rows (c : I → Controller) := ∀ i, RowOf (c i)
variable {r : Rows c}

def testR (c : Controller) (j : CaseOf c) :=
  node (raw (leftTest (arena c) (palette c) j) (env 0) 1)
    (closed (rightTest j) 0)

def answerR (n : Nat) :=
  lam A (app (name 2) (app (name 3) (closed (numeral n) 4)))

theorem testR_eq (c : Controller) (r : RowOf c) (x y : Level) :
    testR c ⟨r,x,y⟩ =
      node (app (lam (Unknown (c.size+9)) (lam EndObs
        (app (callR (arena c) (palette c) r.mode (r.slots none) (r.slots (some 0))
          (name 1) 3) (answerR x.num)))) (name 0)) (closed (expected y.num) 0) := by
  unfold testR leftTest
  rw [raw,raw_closed]
  unfold closed testBody
  rw [raw,raw,raw,raw,raw_call]
  cases x <;> rfl

structure RowOK (s : I → Raw) (c : I → Controller) (r : Rows c) : Prop where
  mode : ModeOK s (width c) (fun i => (r i).mode)
  ghost : Pixel s (d := width c) (fun i => (r i).slots none)
  start : Pixel s (d := width c) (fun i => (r i).slots (some 0))

theorem bTest (h : Control s c) (v : RowOK s c r) (x y : Level) :
    Builds s (fun i => testR (c i) ⟨r i,x,y⟩) := by
  have q := bCall h (Num.fixed s 3) v.mode v.ghost v.start (Builds.const _ (name 1))
  have t := bApp (bLam (bUnknown (controlWidth h))
    (bBind EndObs (bApp q (Builds.const _ (answerR x.num))))) (Builds.const _ (name 0))
  exact (t.node (Builds.const _ (closed (expected y.num) 0))).congr
    (fun i => (testR_eq (c i) (r i) x y).symm)

def doublet {c : Controller} (r : RowOf c) : List (CaseOf c) := [⟨r,one,one⟩,⟨r,two,two⟩]

abbrev Suite (s : I → Raw) (c : I → Controller) (l : ∀ i, List (CaseOf (c i))) :=
  Series s (fun i => testR (c i)) l

theorem bDoublet (h : Control s c) (v : RowOK s c r) :
    Suite s c (fun i => doublet (r i)) :=
  (bTest h v one one).node ((bTest h v two two).node (Builds.const _ nil))

end Matching.Adversary.Run.Print
