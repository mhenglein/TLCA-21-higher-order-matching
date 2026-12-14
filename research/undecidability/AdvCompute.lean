import AdvRun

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
