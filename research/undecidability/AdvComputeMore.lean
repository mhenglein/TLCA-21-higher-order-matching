import AdvComputeRange

/-! Dependent list traversal and reindexing. -/
namespace Matching.Adversary.Run

open Source
variable {I J X Y : Type}
open Tree
variable {s f g h : I → Tree} {t : J → Tree} {p q : Prog} {x y z : Tree}
variable {n m : I → Nat} {b : I → Bool}
variable {A B : I → Type} {E : ∀ i, A i → Tree} {F : ∀ i, B i → Tree}
  {l : ∀ i, List (A i)} {y0 : ∀ i, B i}

theorem Num.pull (a : Num s n) (r : J → I) (u : Builds t (fun j => s (r j))) :
    Num t (fun j => n (r j)) := a.along r u

theorem Bit.pull (a : Bit s b) (r : J → I) (u : Builds t (fun j => s (r j))) :
    Bit t (fun j => b (r j)) := a.along r u

theorem Series.pull (a : Series s E l) (r : J → I) (u : Builds t (fun j => s (r j))) :
    Series t (fun j => E (r j)) (fun j => l (r j)) := a.along r u

theorem Series.flatMap (u : Series s E l) (F : ∀ i, B i → Tree) (op : ∀ i, A i → List (B i))
    (h : Series (mapInput s E) (fun j => F j.1) (fun j => op j.1 j.2)) :
    Series s F (fun i => (l i).flatMap (op i)) := by
  have k := u.foldr (B := fun i => List (B i)) (fun i => cells (F i)) (fun _ => [])
    (fun i a l => op i a ++ l) (Series.nil s F) (by
      let z := foldInput s E (fun i => cells (F i))
      have src := Builds.input z
      have v := h.pull (fun j : Σ i, List (B i) × A i => ⟨j.1,j.2.2⟩)
        (src.left.node src.right.right)
      have rest : Series z (fun j => F j.1) (fun j => j.2.1) := src.right.left
      exact v.append rest)
  refine k.congr ?_
  intro i
  apply congrArg (cells (F i))
  dsimp only
  induction l i <;> simp_all

theorem Series.zip (a : Series s E l) {w : ∀ i, List (B i)} (u : Series s F w)
    (p : ∀ i, (l i).length = (w i).length) :
    Series s (A := fun i => A i × B i) (fun i v => Tree.node (E i v.1) (F i v.2))
      (fun i => (l i).zip (w i)) := by
  let Z := fun i (v : A i × B i) => Tree.node (E i v.1) (F i v.2)
  let n := fun i => (l i).length
  let pick := fun i (j : Fin (n i)) => ((l i)[j.val], (w i)[j.val]'(p i ▸ j.isLt))
  have k := a.length.finRange.map Z pick (by
    let src := mapInput s (fun i (j : Fin (n i)) => num j.val)
    have idx : Num src (fun j => j.2.val) := (Builds.input src).right
    have x := a.pull (fun j : Σ i, Fin (n i) => j.1) (Builds.input src).left
    have y := u.pull (fun j : Σ i, Fin (n i) => j.1) (Builds.input src).left
    exact (x.get idx (fun j => j.2.isLt)).node (y.get idx (fun j => p j.1 ▸ j.2.isLt)))
  refine k.congr ?_
  intro i
  apply congrArg (cells (Z i))
  apply List.ext_getElem
  · simp [p]
  · intro j m u
    simp [pick]

end Matching.Adversary.Run
