import AdvComputeRange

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
