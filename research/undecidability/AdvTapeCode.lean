import AdvTape

/-! Finite lookup and movement of the two stacks next to the head. -/
namespace Matching.Adversary.Run.Tape

open Source
open Run.Tree
variable {I X Y : Type} {s : I → Tree}

theorem table {m n : Nat} {x : I → Fin m} {y : I → Fin n}
    (p : Num s (fun i => (x i).val)) (q : Num s (fun i => (y i).val))
    (f : Fin m → Fin n → Tree) : Builds s (fun i => f (x i) (y i)) := by
  have r : Series s (fun _ j => cells (f j) (List.finRange n))
      (fun _ => List.finRange m) := Builds.const _ _
  have v : Series s (fun i => f (x i)) (fun _ => List.finRange n) := r.select x p
  exact v.select y q

theorem head {l : I → List X} {e : X → Tree} (a : Series s (fun _ => e) l) (x : X) :
    Builds s (fun i => e ((l i).headD x)) := by
  apply Builds.cases a.nonempty
  · let t := {i // nonempty (cells e (l i)) = true}
    have k : Series (fun j : t => s j.val) (fun _ => e) (fun j => l j.val) :=
      a.restrict Subtype.val
    have y : Builds (fun j : t => s j.val)
        (fun j => node (e ((l j.val).headD x)) (cells e (l j.val).tail)) := by
      refine k.congr ?_
      rintro ⟨j,h⟩
      dsimp only
      cases w : l j
      · simp [w,cells,nonempty] at h
      · rfl
    exact y.left
  · refine (Builds.const _ (e x)).congr ?_
    rintro ⟨j,h⟩
    dsimp only
    cases w : l j
    · rfl
    · simp [w,cells,nonempty] at h

def code {n : Nat} (j : Fin n) := num j.val

variable {M : Machine}

def config (q : Config M) :=
  node (code q.state) (node (cells code q.left) (node (code q.scan) (cells code q.right)))

theorem start_program (M : Machine) :
    Builds (cells truth) (fun w => config (initial M w)) := by
  have src : Words (cells truth) id := Builds.input _
  have inp : Series (cells truth) (fun _ => code) (fun w => w.map (input M)) := by
    apply src.map
    let e := mapInput (cells truth) (fun _ => truth)
    have b : Bit e (fun i => i.2) := (Builds.input e).right
    exact (b.cond (Builds.const _ (code M.one)) (Builds.const _ (code M.zero))).congr
      (fun i => by cases i with | mk _ a => cases a <;> rfl)
  exact (Builds.const _ (code M.start)).node ((Builds.const _ nil).node
    ((head inp M.blank).node inp.tail))

theorem move_program (r : Config M → State M) (a : Config M → Letter M)
    (p : Builds config (fun q => code (r q))) (v : Builds config (fun q => code (a q)))
    (d : Move) :
    Builds config (fun q => config (shift q (r q) (a q) d)) := by
  have src := Builds.input (config (M := M))
  have l : Series (config (M := M)) (fun _ => code) (fun q => q.left) := src.right.left
  have u : Series (config (M := M)) (fun _ => code) (fun q => q.right) := src.right.right.right
  cases d
  · exact p.node (l.tail.node ((head l M.blank).node (v.node u)))
  · exact p.node ((v.node l).node ((head u M.blank).node u.tail))
  · exact p.node (l.node (v.node u))

end Matching.Adversary.Run.Tape
