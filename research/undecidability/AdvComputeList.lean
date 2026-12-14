import AdvComputeFold

/-! Exact list programs, including right folds with an extra input
environment. Only the data trees cross the program boundary. -/
namespace Matching.Adversary.Run

open Source
variable {I J X Y : Type}
open Tree
variable {s f g h : I → Tree} {t : J → Tree} {p q : Prog} {x y z : Tree}
variable {n m : I → Nat} {b : I → Bool}
variable {A B : I → Type} {E : ∀ i, A i → Tree} {F : ∀ i, B i → Tree}
  {l : ∀ i, List (A i)} {y0 : ∀ i, B i}

def mapInput (s : I → Tree) (E : ∀ i, A i → Tree) (j : Σ i, A i) :=
  Tree.node (s j.1) (E j.1 j.2)

theorem Series.cons {v : ∀ i, A i} (a : Builds s (fun i => E i (v i))) (u : Series s E l) :
    Series s E (fun i => v i :: l i) := a.node u

theorem Series.nil (s : I → Tree) (E : ∀ i, A i → Tree) : Series s E (fun _ => []) :=
  Builds.const _ .nil

theorem Series.reverse (u : Series s E l) : Series s E (fun i => (l i).reverse) := by
  have k := u.foldl (B := fun i => List (A i)) (fun i => cells (E i)) (fun _ => [])
    (fun _ a b => b :: a) (Series.nil s E) (by
      have src := Builds.input (foldInput s E (fun i => cells (E i)))
      exact src.right.right.node src.right.left)
  refine k.congr ?_
  intro i
  rw [← List.foldr_reverse (f := List.cons),List.foldr_cons_nil]

theorem Series.foldr (u : Series s E l) (F : ∀ i, B i → Tree) (y0 : ∀ i, B i)
    (op : ∀ i, A i → B i → B i) (b : Builds s (fun i => F i (y0 i)))
    (h : Builds (foldInput s E F) (fun j => F j.1 (op j.1 j.2.2 j.2.1))) :
    Builds s (fun i => F i ((l i).foldr (op i) (y0 i))) := by
  refine (u.reverse.foldl F y0 (fun i a v => op i v a) b h).congr ?_
  intro i
  rw [List.foldl_reverse]

theorem Series.map (u : Series s E l) (F : ∀ i, B i → Tree) (op : ∀ i, A i → B i)
    (h : Builds (mapInput s E) (fun j => F j.1 (op j.1 j.2))) :
    Series s F (fun i => (l i).map (op i)) := by
  have k := u.foldr (B := fun i => List (B i)) (fun i => cells (F i)) (fun _ => [])
    (fun i a l => op i a :: l) (Series.nil s F) (by
      have src := Builds.input (foldInput s E (fun i => cells (F i)))
      have v := h.along (fun j : Σ i, List (B i) × A i => ⟨j.1,j.2.2⟩)
        (src.left.node src.right.right)
      exact v.node src.right.left)
  refine k.congr ?_
  intro i
  exact congrArg (cells (F i)) List.map_eq_foldr.symm

theorem Series.append {r : ∀ i, List (A i)} (u : Series s E l) (v : Series s E r) :
    Series s E (fun i => l i ++ r i) := by
  have k := u.foldr (B := fun i => List (A i)) (fun i => cells (E i)) r
    (fun _ a l => a :: l) v (by
      have src := Builds.input (foldInput s E (fun i => cells (E i)))
      exact src.right.right.node src.right.left)
  refine k.congr ?_
  intro i
  exact congrArg (cells (E i)) ((List.foldr_cons_eq_append (f := id)).trans
    (congrArg (· ++ r i) (List.map_id _)))

theorem Series.length (u : Series s E l) : Num s (fun i => (l i).length) := by
  have k := u.foldr (B := fun _ => Nat) (fun _ => num) (fun _ => 0) (fun _ _ n => n+1)
    (Num.fixed s 0) (by
      exact Num.succ (n := fun j : Σ i, Nat × A i => j.2.1) (Builds.input (foldInput s E (fun _ => num))).right.left)
  refine k.congr ?_
  intro i
  dsimp only
  induction l i with
  | nil => rfl
  | cons _ _ ih => exact congrArg (Tree.node .nil) ih

end Matching.Adversary.Run
