import AdvComputeList

/-! Generate finite indices and read entries in a coded list. -/
namespace Matching.Adversary.Run

open Source
variable {I J X Y : Type}
open Tree
variable {s f g h : I → Tree} {t : J → Tree} {p q : Prog} {x y z : Tree}
variable {n m : I → Nat} {b : I → Bool}
variable {A B : I → Type} {E : ∀ i, A i → Tree} {F : ∀ i, B i → Tree}
  {l : ∀ i, List (A i)} {y0 : ∀ i, B i}

theorem cells_map {α β : Type} (e : β → Tree) (f : α → β) (l : List α) :
    cells e (l.map f) = cells (fun a => e (f a)) l := by
  induction l <;> simp_all [cells]

theorem Num.range (h : Num s n) :
    Series s (fun _ => num) (fun i => List.range (n i)) := by
  let v := fun (_ : I) k => cells num (List.range k)
  apply h.recur v (Builds.const _ .nil)
  let src := recEnv s n v
  have current : Series src (fun _ => num) (fun j => List.range j.2.val) :=
    (Builds.input src).right.right
  have pos : Num src (fun j => j.2.val) := (Builds.input src).right.left
  have rest : Series src (fun _ => num) (fun j => [j.2.val]) :=
    pos.node (Builds.const _ .nil)
  refine (current.append rest).congr ?_
  intro j
  exact congrArg (cells num) List.range_succ.symm

theorem Num.finRange (h : Num s n) :
    Series s (A := fun i => Fin (n i)) (fun _ j => num j.val)
      (fun i => List.finRange (n i)) := by
  refine h.range.congr ?_
  intro i
  have k : (List.finRange (n i)).map Fin.val = List.range (n i) := by
    apply List.ext_getElem <;> simp
  exact (congrArg (cells num) k.symm).trans (cells_map num Fin.val _)

theorem Series.tail (a : Series s E l) : Series s E (fun i => (l i).tail) := by
  obtain ⟨p,k⟩ := a
  refine ⟨p.seq (.alt .isNil .snd),fun i => (k i).seq ?_⟩
  intro x
  dsimp only
  cases l i <;> simp [Eval,cells,eq_comm]

theorem Series.drop (a : Series s E l) (h : Num s n) :
    Series s E (fun i => (l i).drop (n i)) := by
  let v := fun i j => cells (E i) ((l i).drop j)
  apply h.recur v
  · exact a
  · let src := recEnv s n v
    have t : Series src (fun j => E j.1) (fun j => (l j.1).drop j.2.val) :=
      (Builds.input src).right.right
    exact t.tail.congr (fun _ => congrArg (cells _) List.tail_drop)

theorem Series.get (a : Series s E l) (h : Num s n) (p : ∀ i, n i < (l i).length) :
    Builds s (fun i => E i ((l i)[n i]'(p i))) := by
  have b : Builds s (fun i => Tree.node (E i ((l i)[n i]'(p i)))
      (cells (E i) ((l i).drop (n i + 1)))) :=
    (a.drop h).congr (fun i => congrArg (cells (E i)) (List.drop_eq_getElem_cons (p i)))
  exact b.left

theorem Series.select {E : ∀ i, Fin (n i) → Tree} (h : Series s E (fun i => List.finRange (n i)))
    (v : ∀ i, Fin (n i)) (k : Num s (fun i => (v i).val)) :
    Builds s (fun i => E i (v i)) := by
  apply (h.get k (fun i => by simp)).congr
  intro i
  exact congrArg (E i) (by simp)

end Matching.Adversary.Run
