import AdvDirectFragment
import AdvTable
import AdvTape

/-! # The direct printer and diagonal argument

Compile the complete typed equation. The only variable types of
unbounded size come from the register arity. Each row has one
application of the unknown and a closed scoring combinator. -/

namespace Matching.Adversary.Run.Print.DirectPrinter

open Source Run Print
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J : Type} {s : I → Raw} {d k : Nat} {Γ : Ctx}
variable {f g t : I → Raw} {k' : I → Nat} {c : I → Controller}
variable {x y : Channel (width c)} {mode : Modes (width c)} {r : Rows c}

def examine (k : Nat) (p q : Raw) := app (app (Print.closed (watchTm 3) k) p) q
def guardResult (k : Nat) (p q : Raw) := app (app (Print.closed Direct.squareOp k) p) q

def haltR (B : Board (Fin d)) (w : Mode (Fin d)) (k : Nat) :=
  let y := name (k+1)
  let b := bodyR (k+2) (name k) (name k) (fun _ => identityR (k+3)) (Arena.Code.finish B w)
  lam (Box d) (lam C (examine (k+2) y (examine (k+2) (sampleR d (k+2) (name k))
    (guardResult (k+2) b y))))

def childR (w : Mode (Fin d)) (v : Raw) (k : Nat) (i : Both d) :=
  app (app v (tokenR w i.1 k)) (tokenR w i.2 k)

def actionR (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d))
    (g : Fin d) (a : Act) (k : Nat) :=
  let y := name (k+3)
  let v := childR w (name (k+2))
  let b := bodyR (k+4) (name k) (name (k+1)) (v (k+5)) (visit B P a w)
  lam (Box d) (lam (Box d) (lam (Direct.Branch d) (lam C
    (examine (k+4) y (examine (k+4) (sampleR d (k+4) (name k))
      (examine (k+4) (sampleR d (k+4) (name (k+1)))
        (examine (k+4) (app (v (k+4) (g,g)) (unitR (k+4))) (guardResult (k+4) b y))))))))

def runR (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d))
    (g x : Fin d) (v : Raw) (k : Nat) :=
  app (app (app (app (app (app v (tokenR w g k)) (tokenR w x k)) (haltR B w k))
    (actionR B P w g (.put true) k)) (actionR B P w g (.put false) k)) (actionR B P w g .get k)

theorem raw_examine (p q : Tm Γ C) (e : Names Γ) :
    raw (testTm p q) e k = examine k (raw p e k) (raw q e k) := rfl

theorem raw_square (p : Tm Γ A) (q : Tm Γ C) (e : Names Γ) :
    raw (Direct.squareTm p q) e k = guardResult k (raw p e k) (raw q e k) := rfl

theorem raw_child (w : Mode (Fin d)) (h : Tm Γ (Direct.Branch d)) (e : Names Γ) (i) :
    raw (Direct.callTm w h i) e k = childR w (raw h e k) k i := by
  rw [Direct.callTm,raw,raw,raw_token,raw_token]
  rfl

theorem raw_halt (B : Board (Fin d)) (w : Mode (Fin d)) (e : Names Γ) :
    raw (Direct.haltTm B w) e k = haltR B w k := by
  rw [Direct.haltTm,raw,raw,Direct.endBody,raw_examine,raw_examine,raw_sample,raw_square,raw_body]
  rfl

theorem raw_action (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d))
    (g : Fin d) (a : Act) (e : Names Γ) :
    raw (Direct.actionTm B P a w g) e k = actionR B P w g a k := by
  rw [Direct.actionTm,raw,raw,raw,raw,Direct.actBody]
  rw [raw_examine,raw_examine,raw_examine,raw_examine,raw_sample,raw_sample,raw_square,raw_body]
  simp only [raw_child,raw]
  rfl

theorem raw_run (B : Board (Fin d)) (P : Palette (Fin d)) (r : Row (Fin d) 1)
    (v : Tm Γ (Direct.Goal d)) (e : Names Γ) :
    raw (Direct.runTm B P v r) e k =
      runR B P r.mode (r.slots none) (r.slots (some 0)) (raw v e k) k := by
  simp only [Direct.runTm,raw,raw_token,raw_halt,raw_action]
  rfl

theorem bGoal (h : Num s k') : Builds s (fun i => ty (Direct.Goal (k' i))) := by
  have box := bBox h
  have out : Builds s (fun _ => ty A) := Builds.const _ _
  have halt := box.node out
  have child := box.node halt
  have op := box.node (box.node (child.node out))
  exact box.node (box.node (halt.node (op.node (op.node (op.node out)))))

theorem bExamine (k : Num s k') (p : Builds s f) (q : Builds s g) :
    Builds s (fun i => examine (k' i) (f i) (g i)) :=
  bApp (bApp (bClosed (watchTm 3) k) p) q

theorem bSquare (k : Num s k') (p : Builds s f) (q : Builds s g) :
    Builds s (fun i => guardResult (k' i) (f i) (g i)) :=
  bApp (bApp (bClosed Direct.squareOp k) p) q

theorem bHalt (h : Control s c) (k : Num s k') (w : ModeOK s (width c) mode) :
    Builds s (fun i => haltR (arena (c i)) (mode i) (k' i)) := by
  have n := controlWidth h
  have k2 := k.succ.succ
  have b := bBind C (bFinish h k2.succ (bName k) (bName k2) w
    (fun i => name (k' i)) (fun i _ => identityR (k' i+3)))
  exact bLam (bBox n) (bBind C (bExamine k2 (bName k.succ)
    (bExamine k2 (bSample n k2 (bName k)) (bSquare k2 b (bName k.succ)))))

theorem bChild (h : Control s c) (k : Num s k') (w : ModeOK s (width c) mode)
    (v : Builds s f) : Table s (width c) (fun i => childR (mode i) (f i) (k' i)) := by
  intro J t r p j q
  have n := (controlWidth h).pull r p
  exact bApp (bApp (v.along r p)
    (bToken n (k.pull r p) (w.pull r p) (x := fun i => (j i).1) q.left))
    (bToken n (k.pull r p) (w.pull r p) (x := fun i => (j i).2) q.right)

theorem bAction (h : Control s c) (k : Num s k') (w : ModeOK s (width c) mode)
    (p : Pixel s x) (a : Act) :
    Builds s (fun i => actionR (arena (c i)) (palette (c i)) (mode i) (x i) a (k' i)) := by
  have n := controlWidth h
  have box := bBox n
  have branch : Builds s (fun i => ty (Direct.Branch (width c i))) :=
    box.node (box.node (Builds.const _ (ty A)))
  have k3 := k.succ.succ.succ
  have k4 := k3.succ
  have z := bName k.succ.succ
  have first := bChild h k4 w z id (Builds.input _) (fun i => (x i,x i)) (bPair p p)
  have b := bBind C (bVisit h k4.succ (bName k) (bName k.succ) (bName k4)
    (u' := fun i => childR (mode i) (name (k' i+2)) (k' i+5))
    (fun r p => bChild h k4.succ w z r p) a w)
  exact bLam box (bLam box (bLam branch (bBind C
    (bExamine k4 (bName k3) (bExamine k4 (bSample n k4 (bName k))
      (bExamine k4 (bSample n k4 (bName k.succ))
        (bExamine k4 (bApp first (bUnit k4)) (bSquare k4 b (bName k3)))))))))

theorem bRun (h : Control s c) (k : Num s k') (w : ModeOK s (width c) mode)
    (p : Pixel s x) (q : Pixel s y) (b : Builds s f) :
    Builds s (fun i => runR (arena (c i)) (palette (c i)) (mode i) (x i) (y i) (f i)
      (k' i)) :=
  bApp (bApp (bApp (bApp (bApp (bApp b (bToken (controlWidth h) k w p))
    (bToken (controlWidth h) k w q)) (bHalt h k w))
    (bAction h k w p (.put true))) (bAction h k w p (.put false))) (bAction h k w p .get)

/-! One entry per row. Fold the list into nested applications. -/

abbrev Record (c : Controller) := Pack.Item (Slot c.size)

def recordR (level : Nat) (c : Controller) (j : Record c) : Raw :=
  app (Print.closed (Direct.shareStep j.1) (level+1))
    (runR (arena c) (palette c) j.2.mode (j.2.slots none) (j.2.slots (some 0)) (name level) (level+1))

abbrev Records (level : Nat) (s : I → Raw) (c : I → Controller) (l : ∀ i, List (Record (c i))) :=
  Series s (fun i => recordR level (c i)) l

theorem bRecord (level : Nat) (h : Control s c) (v : RowOK s c r) (k : Pack.Kind) :
    Builds s (fun i => recordR level (c i) (k,r i)) :=
  bApp (Builds.const _ (Print.closed (Direct.shareStep k) (level+1)))
    (bRun h (Num.fixed s (level+1)) v.mode v.ghost v.start (Builds.const _ (name level)))

theorem bHitRows (level : Nat) (h : Control s c) :
    Records level s c (fun i => (acceptRows (arena (c i)) (palette (c i))).map (fun u => (.hit,u))) := by
  have g := ghostPixel h
  have high := bRecord level h (r := fun i => hi (arena (c i))) ⟨.high,g,g⟩ .hit
  have low := bRecord level h (r := fun i => lo (arena (c i))) ⟨.low,g,g⟩ .hit
  have game' := fun b => bRecord level h (r := fun i => game b (Arena.Code.start (arena (c i)) b))
    ⟨.game b,g,initPixel h b⟩ .hit
  simp only [acceptRows,profiles,List.map_cons,List.map_map]
  refine high.node (low.node ((game' false).node ((game' true).node ?_)))
  apply (bPairs (controlWidth h)).map
  have src := Builds.input (colorEnv s c)
  let j := fun t : Σ i, Both (width c i) => t.1
  exact bRecord level (c := fun t => c (j t))
    (r := fun t => mix (Arena.begin t.2.1 t.2.2))
    (h.along j src.left) ⟨.mix,src.right.left,src.right.right⟩ .hit

theorem bGuardGroup (level : Nat) (h : Control s c) (p : Pixel s x) :
    Records level s c (fun i => (.guard,same (x i)) ::
      ((profiles (palette (c i))).map (group (x i))).map (fun u => (.guard,u))) := by
  refine (bRecord level h (r := fun i => same (x i)) ⟨.same p,p,p⟩ .guard).node ?_
  simp only [profiles,List.map_map]
  apply (bPairs (controlWidth h)).map
  have src := Builds.input (colorEnv s c)
  let j := fun t : Σ i, Both (width c i) => t.1
  exact bRecord level (c := fun t => c (j t))
    (r := fun t => group (x (j t)) (Arena.begin t.2.1 t.2.2)) (h.along j src.left)
    ⟨.group (p.pull j src.left),src.right.left,src.right.right⟩ .guard

theorem bGuardRows (level : Nat) (h : Control s c) :
    Records level s c (fun i => (guardRows (palette (c i))).map (fun u => (.guard,u))) := by
  simp only [guardRows,List.map_flatMap,List.map_cons]
  apply (controlWidth h).finRange.flatMap
  have src := Builds.input (lookupEnv s (width c))
  let j := fun t : Σ i, Fin (width c i) => t.1
  have a : Control (lookupEnv s (width c)) (fun t => c (j t)) := h.along j src.left
  have p : Pixel (lookupEnv s (width c)) (d := fun t => width c (j t)) (fun t => t.2) :=
    src.right
  exact bGuardGroup level (c := fun t => c (j t)) (x := fun t => t.2) a p

theorem bScript (level : Nat) (h : Control s c) :
    Records level s c (fun i => Pack.script (arena (c i)) (palette (c i))) := by
  have g := ghostPixel h
  have b := bRecord level h (r := fun i => Paths.kill (arena (c i))) ⟨.kill,g,g⟩ .close
  exact b.node ((bHitRows level h).append (bGuardRows level h))

def compactR (level : Nat) (c : Controller) (l : List (Record c)) :=
  l.foldr (fun i v => app (recordR level c i) v) (Print.closed (numeral 2) (level+1))

theorem raw_collect (level : Nat) (c : Controller) (l : List (Record c)) :
    raw (Direct.checkList (arena c) (palette c) (Tm.var (.vz (Γ := []))) l) (env level) (level+1) = compactR level c l := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    change raw (.app (.app (Direct.shareStep i.1)
      (Direct.runTm (arena c) (palette c) (Tm.var (.vz (Γ := []))) i.2))
      (Direct.checkList (arena c) (palette c) (Tm.var (.vz (Γ := []))) t)) (env level)
        (level+1) = _
    rw [raw,raw,raw_run,ih]
    rcases i with ⟨k,r⟩
    cases k <;> rfl

theorem bCompact {level : Nat} {l : ∀ i, List (Record (c i))} (v : Records level s c l) :
    Builds s (fun i => compactR level (c i) (l i)) := by
  let fields := foldInput s (fun i => recordR level (c i)) (fun _ => @id Raw)
  have src := Builds.input fields
  exact v.foldr (B := fun _ => Raw) (fun _ => id) (fun _ => Print.closed (numeral 2) (level+1))
    (fun i j a => app (recordR level (c i) j) a)
    (Builds.const _ _) (bApp src.right.right src.right.left)

theorem print_instance (h : Control s c) :
    Builds s (fun i => encode (Direct.fixed (c i).machine)) := by
  have names := (bGoal (controlWidth h)).node (Builds.const _ nil)
  have left := (bCompact (bScript 0 h)).congr (fun i => (raw_collect 0 (c i) _).symm)
  exact names.node ((Builds.const _ (ty C)).node
    (left.node (Builds.const _ (Print.closed (numeral 2) 0))))

end Matching.Adversary.Run.Print.DirectPrinter

/-! Specialize the existing tape-machine diagonal to the new compiler.
There is no external undecidability premise. -/
namespace Matching.Adversary.Run.Seven

open Source
open Tape (Machine Stops DecidesAt)

theorem print_matching : Words controllerCode (fun c => output (Direct.fixed c.machine)) :=
  @outputProgram Controller controllerCode (fun c => Direct.fixed c.machine)
    (@Print.DirectPrinter.print_instance Controller controllerCode (fun c => c) (Builds.input controllerCode))

def matchingCompiler : Compiler output Direct.Restricted Solvable where
  build c := Direct.fixed c.machine
  printer := print_matching
  promise _ := Direct.fixed_shape _
  correct _ := Direct.reduction _

def pureCompiler : Compiler output Direct.Restricted Direct.SimpleSolvable where
  build := matchingCompiler.build
  printer := matchingCompiler.printer
  promise := matchingCompiler.promise
  correct c := Direct.simple_reduction c.machine

theorem reduction (M : Machine) :
    ∃ F : Bits → Problem, Words (cells truth) (fun w => output (F w)) ∧
      ∀ w, Direct.Restricted (F w) ∧ (Stops M w true ↔ Solvable (F w)) :=
  matchingCompiler.reduction M

theorem diagonal (M : Machine) :
    ∃ P, Direct.Restricted P ∧ (Stops M (output P) false ↔ Solvable P) :=
  matchingCompiler.self M false

theorem undecidable (M : Machine) :
    ¬ ∀ P, Direct.Restricted P → DecidesAt M (output P) (Solvable P) :=
  matchingCompiler.undecidable M

theorem pure_undecidable (M : Machine) :
    ¬ ∀ P, Direct.Restricted P → DecidesAt M (output P) (Direct.SimpleSolvable P) :=
  pureCompiler.undecidable M

theorem open_undecidable (M : Machine) :
    ¬ ∀ P, Direct.Restricted P → DecidesAt M (output P) (OpenSolvable P) := by
  intro h
  apply undecidable M
  intro P k
  rw [← Matching.open_iff]
  exact h P k

theorem negative_unrecognizable (M : Machine) :
    ¬ ∀ P, Direct.Restricted P → (Stops M (output P) true ↔ ¬ Solvable P) :=
  matchingCompiler.negative_unrecognizable M

end Matching.Adversary.Run.Seven
