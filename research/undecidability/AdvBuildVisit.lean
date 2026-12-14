import AdvBuildAnswer

/-! A visit may read a pair of slots, recurse through all child answers
or compare two outside tests. This covers every row of the printer. -/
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

theorem bGrid (h : Control s c) (k : Num s k') (l : Builds s f) (r : Builds s g)
    (b : Builds s z) (t : Table s (width c) u') (a : Act) (v : Bool) :
    Builds s (fun i => feed (f i) (fun x => feed (g i) (fun y =>
      cellR (k' i) (z i) (u' i) (((arena (c i)).game v).next a x y)))) := by
  apply bSupply (controlWidth h) l
  intro J e j env x p
  apply bSupply ((controlWidth h).pull j env) (r.along j env)
  intro K d₁ q src y w
  let base := fun i => j (q i)
  have get := env.along q src
  exact bCell (c := fun i => c (base i)) (h.along base get) (k.pull base get)
    (b.along base get) (tablePull t base get) (p.pull q src) w a v

theorem bVisit (h : Control s c) (k : Num s k') (l : Builds s f) (r : Builds s g)
    (b : Builds s z) (t : Table s (width c) u') (a : Act) (w : ModeOK s (width c) mode) :
    Builds s (fun i => use (opsR (k' i) (f i) (g i) (u' i)) (z i)
      (visit (arena (c i)) (palette (c i)) a (mode i))) := by
  have n := controlWidth h
  have ghost := bApp (t id (Builds.input _) (fun i =>
    ((arena (c i)).ghost,(arena (c i)).ghost))
    (bPair (ghostPixel h) (ghostPixel h))) b
  cases w with
  | high | low | kill => exact ghost
  | mix =>
    let z' := fun i => (palette (c i)).pairs.foldr (fun j v => app (u' i j) v) (z i)
    have inner := bSupply n r (q := fun i _ => z' i)
      (fun j src _ _ => (bChain h b t).along j src)
    refine (bSupply n l (q := fun i _ => feed (d := width c i) (g i) (fun _ => z' i))
      (fun j src _ _ => inner.along j src)).congr ?_
    intro i
    simp only [visit,use,use_chain]
    rfl
  | @same x p =>
    have q := bApp (t id (Builds.input _) (fun i => (x i,x i)) (bPair p p)) b
    refine (bMult k (bMult k b (bMult k (bOutside n k l p) (bOutside n k r p))) q).congr ?_
    intro i
    simp only [visit,use]
    rw [use_outside _ _ _ _ _ .left (f i) (fun _ => rfl),
        use_outside _ _ _ _ _ .right (g i) (fun _ => rfl)]
    rfl
  | group p =>
    refine (bMult k (bMult k b (bMult k (bBoth n k l p) (bBoth n k r p)))
      (bAll h k b t)).congr ?_
    intro i
    simp only [visit,use,use_all]
    rw [use_both _ _ _ _ _ .left (f i) (fun _ => rfl),
        use_both _ _ _ _ _ .right (g i) (fun _ => rfl)]
    rfl
  | game v =>
    refine (bGrid h k l r b t a v).congr ?_
    intro i
    simp only [visit,use,use_cell]
    rfl

end Matching.Adversary.Run.Print
