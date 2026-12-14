import AdvQuote

/-! Exact encoders for the types and the fixed subterms. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' : I → Nat}

theorem bName (h : Num s k') : Builds s (fun i => name (k' i)) :=
  (Builds.const _ .nil).node h

theorem bApp (l : Builds s f) (r : Builds s g) :
    Builds s (fun i => app (f i) (g i)) :=
  (Builds.const _ _).node (l.node r)

theorem bLam (p : Builds s (fun i => ty (u i))) (q : Builds s f) :
    Builds s (fun i => lam (u i) (f i)) :=
  (Builds.const _ _).node (p.node q)

theorem bBind (a : Ty) (q : Builds s f) :
    Builds s (fun i => lam a (f i)) :=
  bLam (u := fun _ => a) (Builds.const _ _) q

theorem bFixed (t : Tm Γ a) (e : I → Names Γ) (n : Num s k')
    (v : ∀ {b} (j : Var Γ b), Builds s (fun i => e i j)) :
    Builds s (fun i => raw t (e i) (k' i)) := by
  induction t generalizing k' with
  | var j => exact v j
  | con => exact Builds.const _ _
  | app _ _ l r => exact bApp (l e n v) (r e n v)
  | lam _ ih =>
    apply bBind
    apply ih (fun i => add (name (k' i)) (e i)) n.succ
    intro _ j
    cases j with
    | vz => exact bName n
    | vs j => exact v j

theorem bClosed (t : Tm [] a) (n : Num s k') :
    Builds s (fun i => closed t (k' i)) :=
  bFixed t (fun _ => env 0) n (fun j => nomatch j)

theorem bArrow (l : Builds s (fun i => ty (u i))) (r : Builds s (fun i => ty (v i))) :
    Builds s (fun i => ty (u i ⇒ v i)) := l.node r

theorem bBox (h : Num s k') : Builds s (fun i => ty (Box (k' i))) := by
  apply h.recur (fun _ j => ty (Box j)) (Builds.const _ _)
  have v := Builds.input (recEnv s k' (fun _ j => ty (Box j)))
  exact (Builds.const _ (ty C)).node v.right.right

theorem bUnknown (h : Num s k') : Builds s (fun i => ty (Unknown (k' i))) := by
  have box := bBox h
  have out : Builds s (fun _ => ty Out) := Builds.const _ _
  have halt := box.node out
  have child := box.node halt
  have step := box.node (box.node (child.node out))
  exact box.node (halt.node (step.node (step.node (step.node out))))

theorem bBoxRepeat (n : Num s k') (b : Builds s f) :
    Builds s (fun i => Nat.repeat (lam C) (k' i) (f i)) := by
  let v := fun i j => Nat.repeat (lam C) j (f i)
  apply n.recur v b
  have r := Builds.input (recEnv s k' v)
  exact bBind C r.right.right

end Matching.Adversary.Run.Print
