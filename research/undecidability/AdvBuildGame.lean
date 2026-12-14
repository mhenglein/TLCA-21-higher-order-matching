import AdvBuildCell

/-! The two game tables in the matching instance. The first has a
fixed finite cursor. The second uses the supplied controller table. -/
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
variable {z : I → Raw}

theorem bStamp (h : Control s c) (k : Num s k') (b : Builds s z)
    (t : Table s (width c) u') (p : Pixel s y) (a : Act) (v : Queue.Cursor) :
    Builds s (fun i => stepR (Queue.fifoRep (c i).size) Queue.stamp v a
      (y i) (k' i) (z i) (u' i)) := by
  cases a with
  | put l =>
    let out := fun d => Queue.stamp.put v l d
    apply bSome k' (fun i d => (hueCode (c i).size (out d).1,
      stateCode (Queue.fifoRep (c i).size) (out d).2)) b t
    intro d
    exact (((controlSize h).add (Num.fixed _ 5)).add (Num.fixed _ (out d).1.val)).node
      (Num.fixed _ (Queue.index (out d).2).val)
  | get =>
    exact bGet h k b t p
      (fun i a => stateCode (Queue.fifoRep (c i).size) (Queue.stamp.get v a))
      (fun a => Num.fixed _ (Queue.index (Queue.stamp.get v a)).val)

theorem bData (h : Control s c) (k : Num s k') (b : Builds s z)
    (t : Table s (width c) u') (p : Pixel s y) (a : Act)
    (j : ∀ i, Fin (c i).size) (q : Num s (fun i => (j i).val)) :
    Builds s (fun i => stepR (Queue.dataRep (c i).machine) (Queue.dataGame (c i).machine)
      (j i) a (y i) (k' i) (z i) (u' i)) := by
  have tape := bEntry h (x := j) q
  cases a with
  | put l =>
    apply bSome k' (fun i _ => (hueCode (c i).size (Queue.mark false l),
      stateCode (Queue.dataRep (c i).machine) ((c i).machine.put (j i) l))) b t
    intro _
    apply Builds.node (((controlSize h).add (Num.fixed _ 5)).add
      (Num.fixed _ (Queue.mark false l).val))
    cases l
    · exact tape.right.left
    · exact tape.right.right.left
  | get =>
    apply bGet h k b t p (fun i a => stateCode (Queue.dataRep (c i).machine)
      ((c i).machine.get (j i) (Queue.rightBit a)))
    intro a
    cases Queue.rightBit a
    · exact tape.right.right.right.left
    · exact tape.right.right.right.right

theorem bCell (h : Control s c) (k : Num s k') (b : Builds s z)
    (t : Table s (width c) u') (p : Pixel s x) (q : Pixel s y) (a : Act) (v : Bool) :
    Builds s (fun i => cellR (k' i) (z i) (u' i)
      (((arena (c i)).game v).next a (x i) (y i))) := by
  have test := p.lt ((controlSize h).add (Num.fixed _ 5))
  cases v
  · have r := bCursor p (fun i j => stepR (Queue.fifoRep (c i).size) Queue.stamp j a
        (y i) (k' i) (z i) (u' i)) (bStamp h k b t q a)
    refine (test.cond r (bUnit k)).congr ?_
    intro i
    simp only [decide_eq_true_eq]
    exact (stepR_if (Queue.fifoRep (c i).size) Queue.stamp (x' := x i)
      (Queue.decodeCursor (x i).val) (fun _ => rfl) a (y i) (k' i) (z i) (u' i)).symm
  · have r := bData h k b t q a (fun i => dataIndex (c i) (x i).val) (bDataIndex h p)
    refine (test.cond r (bUnit k)).congr ?_
    intro i
    simp only [decide_eq_true_eq]
    exact (stepR_if (Queue.dataRep (c i).machine) (Queue.dataGame (c i).machine)
      (x' := x i) (dataIndex (c i) (x i).val) (fun _ => rfl) a (y i) (k' i) (z i) (u' i)).symm

end Matching.Adversary.Run.Print
