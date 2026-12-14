import AdvComputeTree

/-! A finite program constructs exactly the framed input read by
the controller. The output here is a coded list of Boolean bits. -/
namespace Matching.Adversary.Run

open Source
variable {I J X Y : Type}
open Tree
variable {s f g h : I → Tree} {t : J → Tree} {p q : Prog} {x y z : Tree}

abbrev Words (s : I → Tree) (w : I → Source.Bits) :=
  Series s (fun _ => truth) w

theorem escape_fold (w : Source.Bits) :
    w.foldr (fun b r => true :: b :: r) [] = escape w := by
  induction w <;> simp_all [escape]

theorem Words.escape {w : I → Source.Bits} (a : Words s w) :
    Words s (fun i => Run.escape (w i)) := by
  have k := a.foldr (B := fun _ => Source.Bits) (fun _ => cells truth) (fun _ => [])
    (fun _ b r => true :: b :: r) (Builds.const _ .nil) (by
      have src := Builds.input (foldInput s (fun _ => truth) (fun _ => cells truth))
      exact (Bit.fixed _ true).node (src.right.right.node src.right.left))
  exact k.congr fun i => congrArg (cells truth) (escape_fold _)

theorem Words.frame {w : I → Source.Bits} (a : Words s w) :
    Words s (fun i => Run.frame (w i)) := by
  have fin : Words s (fun _ => [false]) := Builds.const _ _
  exact a.escape.append fin

theorem serialize : Words id bits := by
  apply Builds.treeRec (fun u => cells truth (bits u))
  let src := fun j : Tree × Tree => node (cells truth (bits j.1)) (cells truth (bits j.2))
  have l : Words src (fun j => bits j.1) := (Builds.input src).left
  have r : Words src (fun j => bits j.2) := (Builds.input src).right
  exact l.frame.append r.escape

theorem Builds.frame_bits (a : Builds s f) : Words s (fun i => frame (bits (f i))) :=
  (serialize.frame).along f a

end Matching.Adversary.Run
