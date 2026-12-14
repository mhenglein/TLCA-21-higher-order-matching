import AdvBuildPairs
import AdvLoad

/-! Access to the finite table, the colour slots and the queue cursor.
The two finite case analyses below work for arbitrary output trees. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}
variable {c : I → Controller}

abbrev Control (s : I → Raw) (c : I → Controller) :=
  Builds s (fun i => controllerCode (c i))
abbrev width (c : I → Controller) (i : I) := (c i).size + 9
abbrev arena (c : Controller) := board c.machine
abbrev palette (c : Controller) := canonical (c.size + 6)

theorem controlSize (h : Control s c) : Num s (fun i => (c i).size) := h.left

theorem controlWidth (h : Control s c) : Num s (width c) :=
  (controlSize h).add (Num.fixed s 9)

theorem ghostPixel (h : Control s c) :
    Pixel s (d := width c) (fun i => (arena (c i)).ghost) :=
  (controlSize h).add (Num.fixed s 8)

theorem initPixel (h : Control s c) (b : Bool) :
    Pixel s (d := width c) (fun i => ((arena (c i)).game b).initial) := by
  cases b
  · exact Num.fixed _ 1
  · exact h.right.left

theorem bEntry {x : ∀ i, Fin (c i).size} (h : Control s c)
    (p : Num s (fun i => (x i).val)) :
    Builds s (fun i => entry (c i) (x i)) := by
  have t : Series s (fun i => entry (c i)) (fun i => List.finRange (c i).size) := h.right.right
  exact t.select x p

def dataIndex (c : Controller) (n : Nat) : Fin c.size :=
  if h : n < c.size then ⟨n,h⟩ else c.machine.start

theorem bDataIndex (h : Control s c) (p : Num s k') :
    Num s (fun i => (dataIndex (c i) (k' i)).val) := by
  have q : Num s (fun i => (c i).machine.start.val) := h.right.left
  refine (Num.cond (p.lt (controlSize h)) p q).congr ?_
  intro i
  by_cases l : k' i < (c i).size <;> simp [l,dataIndex]

theorem bCursor (p : Num s k') (f : I → Queue.Cursor → Raw)
    (a : ∀ v, Builds s (fun i => f i v)) :
    Builds s (fun i => f i (Queue.decodeCursor (k' i))) := by
  have test := fun n => p.eq (Num.fixed _ n)
  refine ((test 1).cond (a (some (false,false)))
    ((test 2).cond (a (some (false,true)))
    ((test 3).cond (a (some (true,false)))
    ((test 4).cond (a (some (true,true))) (a none))))).congr ?_
  intro i
  match k' i with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | n+5 => rfl

open Colours (Hue)

theorem bHue {x : Channel (width c)} (h : Control s c) (p : Pixel s x)
    (f : I → Option Hue → Raw) (a : ∀ v, Builds s (fun i => f i v)) :
    Builds s (fun i => f i (decodeHue (x i))) := by
  have test := fun n => p.eq ((controlSize h).add (Num.fixed _ n))
  refine ((test 5).cond (a (some 0)) ((test 6).cond (a (some 1))
    ((test 7).cond (a (some 2)) (a none)))).congr ?_
  intro i
  simp only [decodeHue,decide_eq_true_eq]
  by_cases a : (x i).val = (c i).size + 5 <;>
    by_cases b : (x i).val = (c i).size + 6 <;>
    by_cases g : (x i).val = (c i).size + 7 <;> simp [a,b,g]

theorem bAccept {x : Channel (width c)} (h : Control s c) (p : Pixel s x)
    (b : Bool) : Bit s (fun i => ((arena (c i)).game b).accept (x i)) := by
  have test := p.lt ((controlSize h).add (Num.fixed _ 5))
  cases b
  · have q := bCursor p (fun _ v => truth (Queue.stamp.ok v))
      (fun _ => Builds.const _ _)
    refine (test.cond q (Bit.fixed _ false)).congr ?_
    intro i
    by_cases e : (x i).val < (c i).size + 5 <;>
      simp [arena,board,queueGame,decodeState,e,Queue.fifoRep]
  · have q := bEntry h (x := fun i => dataIndex (c i) (x i).val) (bDataIndex h p)
    refine (test.cond q.left (Bit.fixed _ false)).congr ?_
    intro i
    by_cases e : (x i).val < (c i).size + 5 <;>
      simp [arena,board,queueGame,decodeState,e,Queue.dataRep,Queue.dataGame,dataIndex]

end Matching.Adversary.Run.Print
