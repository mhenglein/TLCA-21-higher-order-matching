import AdvComputeOps

/-! Build a list fold by repeatedly inspecting the front of the list.
Element and accumulator types may depend on the input. The finite
program sees only their binary tree codes. -/
namespace Matching.Adversary.Run

open Source
variable {I J X Y : Type}
open Tree
variable {s f g h : I → Tree} {t : J → Tree} {p q : Prog} {x y z : Tree}
variable {n m : I → Nat} {b : I → Bool}
variable {A B : I → Type} {E : ∀ i, A i → Tree} {F : ∀ i, B i → Tree}
  {l : ∀ i, List (A i)} {y0 : ∀ i, B i}

def cells {X : Type} (e : X → Tree) : List X → Tree
  | [] => .nil
  | x :: r => .node (e x) (cells e r)

abbrev Series {I : Type} {A : I → Type} (s : I → Tree)
    (e : ∀ i, A i → Tree) (l : ∀ i, List (A i)) := Builds s (fun i => cells (e i) (l i))

abbrev FoldState (A B : I → Type) := Σ i, List (A i) × B i

def foldState (s : I → Tree) (E : ∀ i, A i → Tree) (F : ∀ i, B i → Tree)
    (v : FoldState A B) : Tree :=
  .node (s v.1) (.node (cells (E v.1) v.2.1) (F v.1 v.2.2))

def moreList (v : FoldState A B) := !(v.2.1.isEmpty)

def advanceList (op : ∀ i, B i → A i → B i) : FoldState A B → FoldState A B
  | ⟨i,[],b⟩ => ⟨i,[],b⟩
  | ⟨i,x :: r,b⟩ => ⟨i,r,op i b x⟩

def element (v : {v : FoldState A B // moreList v = true}) : A v.val.1 :=
  v.val.2.1.head (by
    have h := v.property
    simp [moreList] at h
    exact h)

def foldInput (s : I → Tree) (E : ∀ i, A i → Tree) (F : ∀ i, B i → Tree)
    (j : Σ i, B i × A i) :=
  Tree.node (s j.1) (.node (F j.1 j.2.1) (E j.1 j.2.2))

theorem fold_guard (s : I → Tree) (E : ∀ i, A i → Tree) (F : ∀ i, B i → Tree) :
    Bit (foldState s E F) moreList := by
  have h : Series (foldState s E F) (fun v => E v.1) (fun v => v.2.1) :=
    (Builds.input _).right.left
  refine h.nonempty.congr ?_
  rintro ⟨i,l,b⟩
  cases l <;> rfl

theorem fold_step {op : ∀ i, B i → A i → B i}
    (h : Builds (foldInput s E F) (fun j => F j.1 (op j.1 j.2.1 j.2.2))) :
    Builds (fun v : {v : FoldState A B // moreList v = true} => foldState s E F v.val)
      (fun v => foldState s E F (advanceList op v.val)) := by
  let V := {v : FoldState A B // moreList v = true}
  let src := fun v : V => foldState s E F v.val
  have top : Builds src (fun v => s v.val.1) := (Builds.input src).left
  have acc : Builds src (fun v => F v.val.1 v.val.2.2) := (Builds.input src).right.right
  have rest : Series src (fun v => E v.val.1) (fun v => v.val.2.1) :=
    (Builds.input src).right.left
  have pair : Builds src (fun v => Tree.node (E v.val.1 (element v))
      (cells (E v.val.1) v.val.2.1.tail)) := by
    refine rest.congr ?_
    rintro ⟨⟨i,_|⟨x,r⟩,b⟩,w⟩
    · cases w
    · rfl
  have computed := h.along (fun v : V => ⟨v.val.1,v.val.2.2,element v⟩) (top.node (acc.node pair.left))
  refine (top.node (pair.right.node computed)).congr ?_
  rintro ⟨⟨i,_|⟨x,r⟩,b⟩,w⟩
  · cases w
  · rfl

theorem fold_path (op : ∀ i, B i → A i → B i) (i : I) (x : List (A i)) (b : B i) :
    Path (fun u v => moreList u = true ∧ v = advanceList op u)
      ⟨i,x,b⟩ ⟨i,[],x.foldl (op i) b⟩ := by
  induction x generalizing b with
  | nil => exact .stop
  | cons a x ih => exact .next ⟨rfl,rfl⟩ (ih (op i b a))

theorem Series.foldl (u : Series s E l) (F : ∀ i, B i → Tree) (y0 : ∀ i, B i)
    (op : ∀ i, B i → A i → B i) (b : Builds s (fun i => F i (y0 i)))
    (h : Builds (foldInput s E F) (fun j => F j.1 (op j.1 j.2.1 j.2.2))) :
    Builds s (fun i => F i ((l i).foldl (op i) (y0 i))) := by
  have r := Builds.loopOn (foldState s E F) (advanceList op) moreList
    (fun i => ⟨i,l i,y0 i⟩)
    (fun i => ⟨i,[],(l i).foldl (op i) (y0 i)⟩)
    ((Builds.input s).node (u.node b)) (fold_guard _ _ _) (fold_step h)
    (fun i => fold_path _ _ _ _) (fun _ => rfl)
  exact r.right.right

end Matching.Adversary.Run
