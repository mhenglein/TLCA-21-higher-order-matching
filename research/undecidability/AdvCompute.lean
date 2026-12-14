import AdvRun

/-! # Finite programs for the operations used by the printer -/

/-! Exact computations on a family of inputs. A single finite
program must work on every member. Other inputs are unconstrained. -/
namespace Matching.Adversary.Run

open Source
variable {I J X Y : Type}
open Tree
variable {s f g h : I → Tree} {t : J → Tree} {p q : Prog} {x y z : Tree}

def Maps (p : Prog) (x y : Tree) := ∀ t, Eval p x t ↔ t = y

def Builds (s f : I → Tree) := ∃ p : Prog, ∀ i, Maps p (s i) (f i)

theorem Maps.eq (a : Maps p x y) (r : Eval p x z) : z = y := (a z).mp r

theorem Maps.out (a : Maps p x y) : Eval p x y := (a y).mpr rfl

theorem Maps.seq (a : Maps p x y) (b : Maps q y z) : Maps (.seq p q) x z := by
  intro u
  unfold Maps at a b
  simp only [Eval,a,exists_eq_left,b]

theorem Maps.pair (a : Maps p x y) (b : Maps q x z) : Maps (.pair p q) x (.node y z) := by
  intro u
  unfold Maps at a b
  simp [Eval,a,b]

theorem Maps.fst (a : Maps p x (.node y z)) : Maps (.seq p .fst) x y := by
  apply a.seq
  intro v
  simp [Eval,eq_comm]

theorem Maps.snd (a : Maps p x (.node y z)) : Maps (.seq p .snd) x z := by
  apply a.seq
  intro v
  simp [Eval,eq_comm]

theorem Builds.input (s : I → Tree) : Builds s s := ⟨.id,fun _ _ => Iff.rfl⟩

theorem Builds.node (a : Builds s f) (b : Builds s g) :
    Builds s (fun i => Tree.node (f i) (g i)) := by
  obtain ⟨p,u⟩ := a
  obtain ⟨q,v⟩ := b
  exact ⟨.pair p q,fun i => (u i).pair (v i)⟩

theorem Builds.const (s : I → Tree) (x : Tree) : Builds s (fun _ => x) := by
  induction x with
  | nil => exact ⟨.erase,fun _ _ => Iff.rfl⟩
  | node _ _ a b => exact a.node b

theorem Builds.left (a : Builds s (fun i => Tree.node (f i) (g i))) :
    Builds s f := by
  obtain ⟨p,b⟩ := a
  exact ⟨.seq p .fst,fun i => (b i).fst⟩

theorem Builds.right (a : Builds s (fun i => Tree.node (f i) (g i))) :
    Builds s g := by
  obtain ⟨p,b⟩ := a
  exact ⟨.seq p .snd,fun i => (b i).snd⟩

theorem Builds.restrict (a : Builds s f) (r : J → I) :
    Builds (fun j => s (r j)) (fun j => f (r j)) := by
  obtain ⟨p,b⟩ := a
  exact ⟨p,fun j => b (r j)⟩

theorem Builds.bind (a : Builds s f) (b : Builds f g) : Builds s g := by
  obtain ⟨p,u⟩ := a
  obtain ⟨q,v⟩ := b
  exact ⟨.seq p q,fun i => (u i).seq (v i)⟩

theorem Builds.along (a : Builds s f) (r : J → I)
    (b : Builds t (fun j => s (r j))) : Builds t (fun j => f (r j)) :=
  b.bind (a.restrict r)

theorem Builds.congr (a : Builds s f) (e : ∀ i, f i = g i) : Builds s g := funext e ▸ a

def truth (v : Bool) := if v then Tree.node nil nil else nil

abbrev Bit (s : I → Tree) (b : I → Bool) := Builds s (fun i => truth (b i))

def test (c : Prog) (b : Bool) : Prog :=
  .seq (.pair (c.seq (if b then .isNode else .isNil)) .id) .snd

theorem test_iff {a b : Bool} (u : Maps p x (truth a)) :
    Eval (test p b) x y ↔ a = b ∧ y = x := by
  unfold Maps at u
  cases a <;> cases b <;> simp [test,Eval,u,truth,eq_comm]

theorem Builds.cases {b : I → Bool} (a : Bit s b)
    (l : Builds (fun i : {i // b i = true} => s i.val) (fun i => f i.val))
    (r : Builds (fun i : {i // b i = false} => s i.val) (fun i => f i.val)) :
    Builds s f := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := l
  obtain ⟨u,hu⟩ := r
  refine ⟨.alt (.seq (test p true) q) (.seq (test p false) u),?_⟩
  intro i v
  rw [Eval,Eval,Eval]
  simp only [test_iff (hp i)]
  cases e : b i with
  | false => simpa using hu ⟨i,e⟩ v
  | true => simpa using hq ⟨i,e⟩ v

theorem Builds.cond {b : I → Bool} (a : Bit s b) (l : Builds s f) (r : Builds s g) :
    Builds s (fun i => if b i then f i else g i) := by
  apply Builds.cases a
  · exact (l.restrict Subtype.val).congr (fun i => by simp [i.property])
  · exact (r.restrict Subtype.val).congr (fun i => by simp [i.property])

end Matching.Adversary.Run

/-! A loop tests a computed bit, performs a step as long as it is
true and stops exactly when it is false. -/
namespace Matching.Adversary.Run

open Source
variable {I J X Y : Type}
open Tree
variable {s f g h : I → Tree} {t : J → Tree} {p q : Prog} {x y z : Tree}

def nonempty : Tree → Bool
  | nil => false
  | .node _ _ => true

def classify : Prog := .alt .isNil (.seq .isNode (.pair .erase .erase))

theorem classify_maps (x : Tree) : Maps classify x (truth (nonempty x)) := by
  intro y
  cases x <;> simp [classify,Eval,nonempty,truth]

theorem Builds.nonempty (a : Builds s f) : Bit s (fun i => Run.nonempty (f i)) := by
  obtain ⟨u,b⟩ := a
  exact ⟨u.seq classify,fun i => (b i).seq (classify_maps _)⟩

def loop (p q : Prog) : Prog := .seq (.star (.seq (test p true) q)) (test p false)

theorem loop_eq (p q : Prog) (x y : Tree) :
    Eval (loop p q) x y ↔ Eval (test p false) x y ∨
      ∃ v, Eval (.seq (test p true) q) x v ∧ Eval (loop p q) v y := by
  constructor
  · rintro ⟨z,a,b⟩
    change Path (Eval (.seq (test p true) q)) x z at a
    cases a with
    | stop => exact .inl b
    | next c d => exact .inr ⟨_,c,_,d,b⟩
  · rintro (a|⟨v,c,z,d,b⟩)
    · exact ⟨x,.stop,a⟩
    · exact ⟨z,.next c d,b⟩

theorem Maps.stop (a : Maps p x (truth false)) : Maps (loop p q) x x := by
  intro v
  rw [loop_eq]
  simp [Eval,test_iff a]

theorem Maps.step (a : Maps p x (truth true)) (b : Maps q x y) (c : Maps (loop p q) y z) :
    Maps (loop p q) x z := by
  intro v
  rw [loop_eq]
  unfold Maps at b c
  simp [Eval,test_iff a,b,c]

theorem Builds.loopOn {U : Type} (state : U → Tree) (next : U → U) (run : U → Bool)
    (start finish : I → U)
    (root : Builds s (fun i => state (start i)))
    (testable : Bit state run)
    (movable : Builds (fun u : {u // run u = true} => state u.val)
      (fun u => state (next u.val)))
    (route : ∀ i, Path (fun a b => run a = true ∧ b = next a) (start i) (finish i))
    (done : ∀ i, run (finish i) = false) :
    Builds s (fun i => state (finish i)) := by
  obtain ⟨p,test⟩ := testable
  obtain ⟨q,move⟩ := movable
  have steps : ∀ {u v : U}, Path (fun a b => run a = true ∧ b = next a) u v →
      run v = false → Maps (loop p q) (state u) (state v) := by
    intro u v path
    induction path with
    | stop =>
      intro h
      exact Maps.stop (h ▸ test _)
    | @next u v w a _ k =>
      intro h
      obtain ⟨r,rfl⟩ := a
      have m : Maps p (state u) (truth (run u)) := test u
      rw [r] at m
      exact m.step (move ⟨u,r⟩) (k h)
  exact root.bind ⟨loop p q,fun i => steps (route i) (done i)⟩

end Matching.Adversary.Run

/-! Iteration with a counter. A computation of the step need only
work at the actual indices of the finite traversal. -/
namespace Matching.Adversary.Run

open Source
variable {I J X Y : Type}
open Tree
variable {s f g h : I → Tree} {t : J → Tree} {p q : Prog} {x y z : Tree}
variable {n m : I → Nat} {b : I → Bool}

def num : Nat → Tree
  | 0 => nil
  | n+1 => .node nil (num n)

abbrev Num (s : I → Tree) (f : I → Nat) := Builds s (fun i => num (f i))

theorem Num.fixed (s : I → Tree) (n : Nat) : Num s (fun _ => n) := Builds.const _ _

theorem Num.succ (h : Num s n) : Num s (fun i => n i + 1) :=
  (Builds.const s nil).node h

theorem Num.positive (h : Num s n) : Bit s (fun i => decide (0 < n i)) := by
  refine h.nonempty.congr ?_
  intro i
  change truth (nonempty (num (n i))) = truth (decide (0 < n i))
  cases n i <;> rfl

theorem Builds.iter (n : I → Nat) (v : I → Nat → Tree)
    (first : Builds s (fun i => v i 0))
    (cond : Bit (fun j : I × Nat => v j.1 j.2) (fun j => decide (j.2 < n j.1)))
    (step : Builds (fun j : Σ i, Fin (n i) => v j.1 j.2.val)
      (fun j => v j.1 (j.2.val+1))) :
    Builds s (fun i => v i (n i)) := by
  refine Builds.loopOn (fun j : I × Nat => v j.1 j.2) (fun j => (j.1,j.2+1))
    (fun j => decide (j.2 < n j.1)) (fun i => (i,0)) (fun i => (i,n i)) first cond ?_ ?_
    (fun _ => by simp)
  · exact step.restrict (fun j : {z : I × Nat // decide (z.2 < n z.1) = true} => ⟨j.val.1,j.val.2,of_decide_eq_true j.property⟩)
  · intro i
    have go : ∀ k r : Nat, k+r = n i → Path
        (fun a b : I × Nat => decide (a.2 < n a.1) = true ∧ b = (a.1,a.2+1)) (i,k) (i,n i) := by
      intro k r
      induction r generalizing k with
      | zero =>
        intro e
        have h : k = n i := e
        rw [h]
        exact .stop
      | succ r ih =>
        intro e
        exact .next ⟨decide_eq_true (show k < n i by omega),rfl⟩ (ih (k+1) (by omega))
    exact go 0 _ (Nat.zero_add _)

def recEnv (s : I → Tree) (n : I → Nat) (u : I → Nat → Tree)
    (j : Σ i, Fin (n i)) : Tree :=
  .node (s j.1) (.node (num j.2.val) (u j.1 j.2.val))

def counterState (s : I → Tree) (n : I → Nat) (u : I → Nat → Tree) (i : I) (k : Nat) :=
  Tree.node (num (n i - k)) (.node (s i) (.node (num k) (u i k)))

theorem Num.recur (a : Num s n) (u : I → Nat → Tree)
    (base : Builds s (fun i => u i 0))
    (step : Builds (recEnv s n u) (fun j => u j.1 (j.2.val+1))) :
    Builds s (fun i => u i (n i)) := by
  have result : Builds s (fun i => counterState s n u i (n i)) := by
    apply Builds.iter n (counterState s n u)
    · exact a.node ((Builds.input _).node ((Num.fixed _ 0).node base))
    · let v : I × Nat → Tree := fun j => counterState s n u j.1 j.2
      have k : Num v (fun j => n j.1 - j.2) := (Builds.input v).left
      exact k.positive.congr fun j => by simp [show 0 < n j.1 - j.2 ↔ j.2 < n j.1 by omega]
    · let v : (Σ i, Fin (n i)) → Tree := fun j => counterState s n u j.1 j.2.val
      have tail : Num v (fun j => n j.1 - (j.2.val + 1)) := by
        have e : Builds v (fun j => Tree.node nil (num (n j.1 - (j.2.val + 1)))) := by
          have d : Num v (fun j => n j.1 - j.2.val) := (Builds.input v).left
          refine d.congr ?_
          intro j
          change num (n j.1 - j.2.val) = _
          rw [show n j.1 - j.2.val = (n j.1 - (j.2.val + 1)) + 1 by omega,num]
        exact e.right
      have r : Builds v (recEnv s n u) := (Builds.input v).right
      have z : Num v (fun j => j.2.val) := r.right.left
      exact tail.node (r.left.node (z.succ.node (r.bind step)))
  exact result.right.right.right

end Matching.Adversary.Run

/-! Tests and arithmetic derived from the small tree language. -/
namespace Matching.Adversary.Run

open Source
variable {I J X Y : Type}
open Tree
variable {s f g h : I → Tree} {t : J → Tree} {p q : Prog} {x y z : Tree}
variable {n m : I → Nat} {b : I → Bool}

theorem Bit.fixed (s : I → Tree) (b : Bool) : Bit s (fun _ => b) := Builds.const _ _

theorem Bit.neg (h : Bit s b) : Bit s (fun i => !(b i)) := by
  refine (h.cond (Bit.fixed _ false) (Bit.fixed _ true)).congr ?_
  intro i
  simp only
  cases b i <;> rfl

theorem Bit.and {c : I → Bool} (h : Bit s b) (k : Bit s c) : Bit s (fun i => b i && c i) := by
  refine (h.cond k (Bit.fixed _ false)).congr ?_
  intro i
  simp only
  cases b i <;> rfl

theorem Bit.or {c : I → Bool} (h : Bit s b) (k : Bit s c) : Bit s (fun i => b i || c i) := by
  refine (h.cond (Bit.fixed _ true) k).congr ?_
  intro i
  simp only
  cases b i <;> rfl

theorem Bit.num (h : Bit s b) : Num s (fun i => (b i).toNat) := by
  refine h.congr ?_
  intro i
  simp only
  cases b i <;> rfl

theorem Num.cond (a : Bit s b) (l : Num s n) (r : Num s m) :
    Num s (fun i => if b i then n i else m i) := by
  refine (a.cond l r).congr ?_
  intro i
  simp only
  split <;> rfl

theorem Num.pred (a : Num s n) : Num s (fun i => n i - 1) := by
  apply Builds.cases a.positive
  · let k := {i // decide (0 < n i) = true}
    have h : Builds (fun i : k => s i.val)
        (fun i => Tree.node nil (num (n i.val - 1))) := by
      refine (a.restrict (fun i : k => i.val)).congr ?_
      intro i
      change num (n i.val) = _
      have e : 0 < n i.val := of_decide_eq_true i.property
      rw [show n i.val = (n i.val - 1)+1 by omega,num]
      simp
    exact h.right
  · refine (Num.fixed _ 0).congr ?_
    intro i
    have e : ¬ 0 < n i.val := of_decide_eq_false i.property
    simp [show n i.val = 0 by omega]

theorem Num.add (a : Num s n) (b : Num s m) : Num s (fun i => n i + m i) := by
  apply b.recur (fun i k => num (n i + k)) a
  have h : Num (recEnv s m (fun i k => num (n i + k))) (fun j => n j.1 + j.2.val) :=
    (Builds.input _).right.right
  exact h.succ

theorem Num.sub (a : Num s n) (b : Num s m) : Num s (fun i => n i - m i) := by
  apply b.recur (fun i k => num (n i - k)) a
  have h : Num (recEnv s m (fun i k => num (n i - k))) (fun j => n j.1 - j.2.val) :=
    (Builds.input _).right.right
  exact h.pred.congr fun j => by simp [Nat.sub_sub]

theorem Num.lt (a : Num s n) (b : Num s m) : Bit s (fun i => decide (n i < m i)) :=
  (b.sub a).positive.congr fun i => by simp [show 0 < m i - n i ↔ n i < m i by omega]

theorem Num.le (a : Num s n) (b : Num s m) : Bit s (fun i => decide (n i ≤ m i)) :=
  (b.lt a).neg.congr fun i => by
    by_cases h : m i < n i
    · simp [h,Nat.not_le_of_lt h]
    · simp [h,Nat.le_of_not_lt h]

theorem Num.eq (a : Num s n) (b : Num s m) : Bit s (fun i => decide (n i = m i)) :=
  ((a.le b).and (b.le a)).congr fun i => by
    simp only
    by_cases e : n i = m i
    · simp [e]
    · rcases Nat.lt_or_gt_of_ne e with l|l
      · simp [Nat.not_le_of_lt l,e]
      · simp [Nat.not_le_of_lt l,e]

end Matching.Adversary.Run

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

/-! A traversal with a work stack and a value stack. Each internal
node schedules its children followed by one combination instruction.
Every finite tree admits this computation without a supplied bound. -/
namespace Matching.Adversary.Run

open Source
variable {I J X Y : Type}
open Tree
variable {s f g h : I → Tree} {t : J → Tree} {p q : Prog} {x y z : Tree}

def Prog.choose (a l r : Prog) := Prog.alt (.seq (test a true) l) (.seq (test a false) r)

theorem Maps.yes {r : Prog} (a : Maps p x (truth true)) (l : Maps q x y) :
    Maps (p.choose q r) x y := by
  intro v
  simp [Prog.choose,Eval,test_iff a,l v]

theorem Maps.no {r : Prog} (a : Maps p x (truth false)) (l : Maps r x y) :
    Maps (p.choose q r) x y := by
  intro v
  simp [Prog.choose,Eval,test_iff a,l v]

theorem Maps.input (x : Tree) : Maps .id x x := fun _ => Iff.rfl

theorem Maps.head (x y : Tree) : Maps .fst (.node x y) x := by
  intro v
  simp [Eval,eq_comm]

theorem Maps.tail (x y : Tree) : Maps .snd (.node x y) y := by
  intro v
  simp [Eval,eq_comm]

theorem Maps.nonempty (h : Maps p x y) : Maps (p.seq classify) x (truth (Run.nonempty y)) :=
  h.seq (classify_maps _)

def treeConst : Tree → Prog
  | nil => .erase
  | .node x y => .pair (treeConst x) (treeConst y)

theorem const_maps (x y : Tree) : Maps (treeConst y) x y := by
  induction y with
  | nil => exact fun _ => Iff.rfl
  | node _ _ l r => exact l.pair r

def job (t todo : Tree) := node (node t nil) todo
def mergeJob (todo : Tree) := node nil todo

def jobP (t todo : Prog) : Prog := .pair (.pair t .erase) todo

theorem job_maps {t : Tree} (a : Maps p x t) (b : Maps q x y) :
    Maps (jobP p q) x (job t y) := (a.pair (const_maps _ .nil)).pair b

def workGuard : Prog := .seq .fst classify

def workStep (v : Tree) (op : Prog) : Prog :=
  let tag := Prog.seq .fst .fst
  let after := Prog.seq .fst .snd
  let arg := tag.seq .fst
  let rest := Prog.seq .snd .snd
  let pop := Prog.pair (rest.seq .fst) (.seq .snd .fst)
  let combine := Prog.pair after (.pair (pop.seq op) (rest.seq .snd))
  let split := Prog.pair (jobP (arg.seq .fst) (jobP (arg.seq .snd) (.pair .erase after))) .snd
  let emit := Prog.pair after (.pair (treeConst v) .snd)
  (tag.seq classify).choose ((arg.seq classify).choose split emit) combine

def work (v : Tree) (op : Prog) := loop workGuard (workStep v op)

theorem work_leaf (v todo vs : Tree) (op : Prog) :
    Maps (workStep v op) (node (job nil todo) vs) (node todo (node v vs)) := by
  have queue := Maps.head (job nil todo) vs
  have tag := queue.fst
  exact tag.nonempty.yes (tag.fst.nonempty.no
    (queue.snd.pair ((const_maps _ v).pair (Maps.tail _ _))))

theorem work_node (v todo vs l r : Tree) (op : Prog) :
    Maps (workStep v op) (node (job (node l r) todo) vs)
      (node (job l (job r (mergeJob todo))) vs) := by
  have queue := Maps.head (job (node l r) todo) vs
  have tag := queue.fst
  have arg := tag.fst
  have endTask := (const_maps _ .nil).pair queue.snd
  exact tag.nonempty.yes (arg.nonempty.yes
    ((job_maps arg.fst (job_maps arg.snd endTask)).pair (Maps.tail _ _)))

theorem work_merge (v todo vs l r : Tree) (h : Maps p (node l r) z) :
    Maps (workStep v p) (node (mergeJob todo) (node r (node l vs))) (node todo (node z vs)) := by
  have queue := Maps.head (mergeJob todo) (node r (node l vs))
  have data := Maps.tail (mergeJob todo) (node r (node l vs))
  exact queue.fst.nonempty.no
    (queue.snd.pair (((data.snd.fst.pair data.fst).seq h).pair data.snd.snd))

theorem tree_traversal (F : Tree → Tree)
    (h : ∀ l r, Maps p (node (F l) (F r)) (F (node l r))) (u todo vs : Tree)
    (k : Maps (work (F nil) p) (node todo (node (F u) vs)) z) :
    Maps (work (F nil) p) (node (job u todo) vs) z := by
  induction u generalizing todo vs with
  | nil =>
    exact Maps.step (Maps.head (job nil todo) vs).nonempty (work_leaf _ _ _ p) k
  | node l r a b =>
    have d := Maps.step (Maps.head (mergeJob todo) (node (F r) (node (F l) vs))).nonempty
      (work_merge (F nil) todo vs (F l) (F r) (h l r)) k
    exact Maps.step (Maps.head (job (node l r) todo) vs).nonempty (work_node _ _ _ l r p)
      (a _ _ (b _ _ d))

theorem Builds.treeRec (F : Tree → Tree)
    (h : Builds (fun j : Tree × Tree => Tree.node (F j.1) (F j.2)) (fun j => F (Tree.node j.1 j.2))) :
    Builds id F := by
  obtain ⟨p,k⟩ := h
  let init := Prog.pair (jobP .id .erase) .erase
  refine ⟨.seq (.seq init (work (F nil) p)) (.seq .snd .fst),?_⟩
  intro u
  have start : Maps init u (Tree.node (job u nil) nil) :=
    (job_maps (Maps.input u) (const_maps _ nil)).pair (const_maps _ nil)
  have endRun : Maps (work (F nil) p) (Tree.node nil (Tree.node (F u) nil)) (Tree.node nil (Tree.node (F u) nil)) :=
    Maps.stop (Maps.head nil (Tree.node (F u) nil)).nonempty
  have run := tree_traversal F (p := p) (fun a b => k (a,b)) u nil nil endRun
  exact (start.seq run).seq (Maps.tail _ _).fst

end Matching.Adversary.Run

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
