import AdvBuildWalk

/-! A controller and two initial slots determine a complete call. -/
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

theorem bHalt (h : Control s c) (k : Num s k') (w : ModeOK s (width c) mode) :
    Builds s (fun i => haltR (arena (c i)) (mode i) (k' i)) :=
  bLam (bBox (controlWidth h)) (bBind Obs
    (bApp (bName k.succ) (bDone h k.succ.succ (bName k) w)))

theorem bAction (h : Control s c) (k : Num s k') (w : ModeOK s (width c) mode)
    (p : Pixel s x) (a : Act) :
    Builds s (fun i => actionR (arena (c i)) (palette (c i)) (mode i) (x i) a (k' i)) := by
  have n := controlWidth h
  have b := bBox n
  have children : Builds s (fun i => ty (Child (Box (width c i)))) :=
    b.node (b.node (Builds.const _ (ty Out)))
  have marks : Pairs s (width c) (fun i => (x i,x i) :: (palette (c i)).pairs) :=
    Series.cons (bPair p p) (bPairs n)
  exact bLam b (bLam b (bLam children (bBind Obs
    (bWalk h k.succ.succ.succ.succ (bName k) (bName k.succ) w a
      (bName k.succ.succ) (bName k.succ.succ.succ) marks))))

def callR (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d))
    (g r : Fin d) (z : Raw) (k : Nat) :=
  app (app (app (app (app z (tokenR w r k)) (haltR B w k))
    (actionR B P w g (.put true) k)) (actionR B P w g (.put false) k)) (actionR B P w g .get k)

theorem raw_call (B : Board (Fin d)) (P : Palette (Fin d))
    (r : Arena.Row (Fin d) 1) (x : Var Γ (Unknown d)) (e : Names Γ) :
    raw (call B P r (.var x)) e k =
      callR B P r.mode (r.slots none) (r.slots (some 0)) (e x) k := by
  simp only [call,raw,raw_token,raw_halt,raw_action]
  rfl

theorem bCall (h : Control s c) (k : Num s k') (w : ModeOK s (width c) mode)
    (p : Pixel s x) (q : Pixel s y) (b : Builds s z) :
    Builds s (fun i => callR (arena (c i)) (palette (c i)) (mode i) (x i) (y i) (z i)
      (k' i)) :=
  bApp (bApp (bApp (bApp (bApp b (bToken (controlWidth h) k w q)) (bHalt h k w))
    (bAction h k w p (.put true))) (bAction h k w p (.put false))) (bAction h k w p .get)

end Matching.Adversary.Run.Print
