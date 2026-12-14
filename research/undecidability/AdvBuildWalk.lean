import AdvBuildVisit

/-! Compute the bodies under the answer binders, including the extra
ghost call and any repeated pairs. -/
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

theorem bKeep (k : Num s k') (b : Builds s f) (p : Builds s g) :
    Builds s (fun i => keepR (k' i) (f i) (g i)) :=
  bBind C (bApp (bApp (bClosed (watchTm 1) k.succ) b) (bApp p (bName k)))

theorem bSample (n : Num s d') (k : Num s k') (b : Builds s f) :
    Builds s (fun i => sampleR (d' i) (k' i) (f i)) :=
  bSupply n b (q := fun i _ => unitR (k' i)) (fun r e _ _ => bUnit (k.pull r e))

theorem bDone (h : Control s c) (k : Num s k') (l : Builds s f)
    (w : ModeOK s (width c) mode) :
    Builds s (fun i => doneR (arena (c i)) (mode i) (k' i) (f i)) :=
  bGuard (Num.fixed _ 1) k
    (bKeep k.succ (bSample (controlWidth h) k.succ.succ l)
      (bBind C (bFinish h k.succ.succ.succ l (bName k.succ.succ) w f
        (fun i _ => identityR (k' i+3)))))

theorem bJoin (h : Control s c) (k : Num s k') (l : Builds s f) (r : Builds s g)
    (w : ModeOK s (width c) mode) (a : Act) {u : ∀ i, Links (width c i)}
    (v : ∀ {time}, Num s time → Table s (width c) (fun i j => u i j (time i))) :
    Builds s (fun i => joinR (arena (c i)) (palette (c i)) (mode i) a (k' i) (f i) (g i)
      (u i)) := by
  have n := controlWidth h
  have k2 := k.succ.succ
  have k4 := k2.succ.succ
  have ghost := v k4 id (Builds.input _) (fun i =>
    ((arena (c i)).ghost,(arena (c i)).ghost)) (bPair (ghostPixel h) (ghostPixel h))
  exact bGuard (Num.fixed _ 1) k (bKeep k.succ (bSample n k2 l)
    (bKeep k2 (bSample n k2.succ r) (bKeep k2.succ (bApp ghost (bUnit k4))
      (bBind C (bVisit h k4.succ l r (bName k4) (v k4.succ) a w)))))

theorem bWrap {p : ∀ i, Both (width c i) × Nat} (h : Control s c)
    (w : ModeOK s (width c) mode) (b : Builds s z)
    (v : Builds s (fun i => indexCode (p i))) (a : Builds s f) :
    Builds s (fun i => wrapR (mode i) (z i) (p i) (f i)) := by
  have n := controlWidth h
  have k : Num s (fun i => (p i).2) := v.right
  have x : Pixel s (d := width c) (fun i => (p i).1.1) := v.left.left
  have y : Pixel s (d := width c) (fun i => (p i).1.2) := v.left.right
  exact bApp (bApp (bApp b (bToken n k w x)) (bToken n k w y)) (bBind A a)

theorem bWalk {marks : ∀ i, List (Both (width c i))} {exit : I → Raw}
    (h : Control s c) (k : Num s k') (l : Builds s f) (r : Builds s g)
    (w : ModeOK s (width c) mode) (a : Act) (b : Builds s z) (e : Builds s exit)
    (p : Pairs s (width c) marks) :
    Builds s (fun i => walkR (arena (c i)) (palette (c i)) (mode i) a (k' i)
      (f i) (g i) (z i) (exit i) (marks i) (fun _ => identityR)) := by
  let out := fun i => app (exit i) (joinR (arena (c i)) (palette (c i)) (mode i) a
      (k' i + (marks i).length) (f i) (g i) (savesR (fun _ => identityR) ((marks i).zipIdx (k' i))))
  have numbered := bIndexed p k
  have base : Builds s out := bApp e
    (bJoin h (k.add p.length) l r w a
      (u := fun i => savesR (fun _ => identityR) ((marks i).zipIdx (k' i))) (bSaved numbered))
  apply numbered.foldr (B := fun _ => Raw) (fun _ => id) out
    (fun i => wrapR (mode i) (z i)) base
  let read := foldInput s (fun i (p : Both (width c i) × Nat) => indexCode p)
    (fun _ => @id Raw)
  have src := Builds.input read
  let j := fun u : Σ i, Raw × (Both (width c i) × Nat) => u.1
  exact bWrap (c := fun u => c (j u)) (p := fun u => u.2.2)
    (h.along j src.left) (w.pull j src.left) (b.along j src.left) src.right.right src.right.left

end Matching.Adversary.Run.Print
