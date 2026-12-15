import AdvLoad
import AdvTreeBits
import AdvMulti

/-! # Tape simulation and a diagonal argument for any binary compiler -/

namespace Matching.Adversary.Run

def Accepts (p : Prog) (x : Tree) := ∃ t, Eval p x t

end Matching.Adversary.Run

/-! An ordinary deterministic one-tape machine. State and alphabet
are arbitrary finite sets with distinguished input and halting symbols.
Both sides of the tape extend indefinitely by blanks. -/
namespace Matching.Adversary.Run.Tape

open Source
open Run.Tree
variable {I X Y : Type} {s : I → Tree}

inductive Move where
  | left
  | right
  | stay
  deriving DecidableEq, Repr

structure Machine where
  states : Nat
  alphabet : Nat
  blank : Fin alphabet
  zero : Fin alphabet
  one : Fin alphabet
  start : Fin states
  yes : Fin states
  no : Fin states
  separate : yes ≠ no
  next : Fin states → Fin alphabet → Fin states
  write : Fin states → Fin alphabet → Fin alphabet
  move : Fin states → Fin alphabet → Move

abbrev Letter (M : Machine) := Fin M.alphabet
abbrev State (M : Machine) := Fin M.states

structure Config (M : Machine) where
  state : State M
  left : List (Letter M)
  scan : Letter M
  right : List (Letter M)

def input (M : Machine) (b : Bool) : Letter M := if b then M.one else M.zero

def initial (M : Machine) (w : Source.Bits) : Config M :=
  let v := w.map (input M)
  ⟨M.start,[],v.headD M.blank,v.tail⟩

def final (M : Machine) (b : Bool) : State M := if b then M.yes else M.no

variable {M : Machine}

def halted (q : Config M) : Bool :=
  decide (q.state = M.yes) || decide (q.state = M.no)

def shift (q : Config M) (r : State M) (a : Letter M) : Move → Config M
  | .left => ⟨r,q.left.tail,q.left.headD M.blank,a :: q.right⟩
  | .right => ⟨r,a :: q.left,q.right.headD M.blank,q.right.tail⟩
  | .stay => ⟨r,q.left,a,q.right⟩

def advance (q : Config M) : Config M :=
  if halted q then q else
    shift q (M.next q.state q.scan) (M.write q.state q.scan) (M.move q.state q.scan)

def Reach (q t : Config M) := Path (fun (x y : Config M) => y = advance x) q t

def Stops (M : Machine) (w : Source.Bits) (b : Bool) :=
  ∃ t, Reach (initial M w) t ∧ t.state = final M b

def DecidesAt (M : Machine) (w : Source.Bits) (P : Prop) :=
  ∃ b : Bool, Stops M w b ∧ (b = true ↔ P)

theorem final_halted {q : Config M} {b} (a : q.state = final M b) : halted q = true := by
  cases b <;> simp [halted,a,final]

theorem stable {q t : Config M} (h : Reach q t) (p : halted q = true) : q = t := by
  induction h with
  | stop => rfl
  | @next x y _ a _ ih =>
    have e : y = x := a.trans (by simp [advance,p])
    rw [e] at ih
    exact ih p

theorem unique {q r t : Config M} (h : Reach q r) (k : Reach q t)
    (a : halted r = true) (b : halted t = true) : r = t := by
  induction h generalizing t with
  | stop => exact stable k a
  | @next x y r p e ih =>
    cases k with
    | stop => exact (stable (.next p e) b).symm
    | @next _ v _ u f =>
      have eq : v = y := u.trans p.symm
      rw [eq] at f
      exact ih f a b

theorem unique_stop {w : Source.Bits} {a b} (h : Stops M w a) (k : Stops M w b) : a = b := by
  obtain ⟨q,u,a'⟩ := h
  obtain ⟨t,v,b'⟩ := k
  have e := unique u v (final_halted a') (final_halted b')
  subst t
  have d := a'.symm.trans b'
  cases a <;> cases b <;> simp [final,M.separate,Ne.symm M.separate] at *

theorem rejects_iff {w : Source.Bits} {P : Prop} (h : DecidesAt M w P) :
    Stops M w false ↔ ¬ P := by
  obtain ⟨b,k,a⟩ := h
  constructor
  · exact fun r p => Bool.false_ne_true ((unique_stop r k).trans (a.mpr p))
  · intro r
    cases b
    · exact k
    · exact False.elim (r (a.mp rfl))

/-! Finite lookup and movement of the two stacks next to the head. -/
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

/-! Simulate exactly as many tape steps as the tree program chooses.
The last state has to be the requested halting state. -/

theorem event (M : Machine) (f : State M → Letter M → Tree) :
    Builds (config (M := M)) (fun q => f q.state q.scan) := by
  have h := Builds.input (config (M := M))
  exact table (x := Config.state) (y := Config.scan) h.left h.right.right.left f

theorem reached (M : Machine) (j : State M) :
    Bit (config (M := M)) (fun q => decide (q.state = j)) :=
  event M (fun a _ => truth (decide (a = j)))

theorem step_program (M : Machine) :
    Builds (config (M := M)) (fun q => config (advance q)) := by
  have stop : Bit (config (M := M)) halted := (reached M M.yes).or (reached M M.no)
  let r := fun q : Config M => M.next q.state q.scan
  let a := fun q : Config M => M.write q.state q.scan
  have byMove := move_program r a
    (event M (fun u v => code (M.next u v))) (event M (fun u v => code (M.write u v)))
  have check := fun d => event M (fun u v => truth (decide (M.move u v = d)))
  have l : Bit (config (M := M)) (fun q => decide (M.move q.state q.scan = .left)) := check .left
  have m : Bit (config (M := M)) (fun q => decide (M.move q.state q.scan = .right)) := check .right
  have go := l.cond (byMove .left) (m.cond (byMove .right) (byMove .stay))
  refine (stop.cond (Builds.input _) go).congr ?_
  intro q
  cases h : M.move q.state q.scan <;>
    by_cases e : halted q = true <;> simp [advance,e,h,r,a]

theorem orbit {e : X → Tree} {step : X → X} {p : Prog}
    (h : ∀ x, Maps p (e x) (e (step x))) (x : X) (u : Tree) :
    Path (Eval p) (e x) u ↔
      ∃ y, Path (fun a b => b = step a) x y ∧ u = e y := by
  constructor
  · intro k
    generalize v : e x = w at k
    induction k generalizing x with
    | stop => exact ⟨x,.stop,v.symm⟩
    | next a _ ih =>
      subst_vars
      have l := (h x).eq a
      obtain ⟨y,j,b⟩ := ih (step x) l.symm
      exact ⟨y,.next rfl j,b⟩
  · rintro ⟨y,k,rfl⟩
    induction k with
    | stop => exact .stop
    | @next x _ _ a _ ih =>
      exact .next (((h x) _).mpr (congrArg e a)) ih

theorem simulate (M : Machine) (b : Bool) :
    ∃ p : Prog, ∀ w, Accepts p (cells truth w) ↔ Stops M w b := by
  obtain ⟨init,ini⟩ := start_program M
  obtain ⟨step,mov⟩ := step_program M
  obtain ⟨probe,endTest⟩ := reached M (final M b)
  refine ⟨.seq init (.seq (.star step) (test probe true)),?_⟩
  intro w
  constructor
  · rintro ⟨u,t,r,x,path,check⟩
    have v := (ini w).eq r
    subst t
    obtain ⟨y,j,rfl⟩ := (orbit (e := config) (step := advance) mov _ _).mp path
    exact ⟨y,j,of_decide_eq_true ((test_iff (endTest y)).mp check).1⟩
  · rintro ⟨y,k,e⟩
    refine ⟨config y,_,(ini w).out,config y,?_,?_⟩
    · exact (orbit (e := config) (step := advance) mov _ _).mpr ⟨y,k,rfl⟩
    · exact (test_iff (endTest y)).mpr ⟨decide_eq_true e,rfl⟩

end Matching.Adversary.Run.Tape

/-! The diagonal uses no matching syntax. A program for the negative
instances would yield a controller accepting its own code precisely
when it does not accept that code. -/
namespace Matching.Adversary.Run

open Source
variable {I : Type} {s : I → Tree}

def acceptsInput (c : Controller) (x : Tree) :=
  Queue.Runs c.machine c.machine.start (frame (bits x))

theorem afterPrinter {f : I → Tree} (a : Builds s f) (p : Prog) :
    ∃ q : Prog, ∀ i, Accepts q (s i) ↔ Accepts p (f i) := by
  obtain ⟨r,h⟩ := a
  refine ⟨.seq r p, fun i => ⟨?_,?_⟩⟩
  · rintro ⟨v,u,e,b⟩
    exact ⟨v,(h i).eq e ▸ b⟩
  · rintro ⟨v,b⟩
    exact ⟨v,f i,(h i).out,b⟩

theorem to_queue (p : Prog) :
    ∃ c : Controller, ∀ x, Accepts p x ↔ acceptsInput c x := by
  obtain ⟨q,h⟩ := tree_machine (.seq p .erase)
  obtain ⟨c,a⟩ := one_queue q
  refine ⟨c,fun x => Iff.trans ?_ (a (bits x))⟩
  rw [h]
  constructor
  · rintro ⟨v,b⟩
    refine ⟨.nil,⟨v,b,rfl⟩,?_⟩
    funext i
    simp [single,blank,set,bits]
  · rintro ⟨_,⟨v,b,_⟩,_⟩
    exact ⟨v,b⟩

theorem no_negation {Q : Prop} (h : ¬Q ↔ Q) : False :=
  let a : ¬Q := fun b => h.mpr b b
  a (h.mp a)

end Matching.Adversary.Run

/-! Any exact binary printer from controllers inherits the diagonal.
    Separate the input promise from the interpretation of the output. -/
namespace Matching.Adversary.Run

open Source
open Tape (Machine Stops DecidesAt simulate rejects_iff)
variable {X : Type} {s : X → Tree} {code : X → Bits} {yes good : X → Prop}

structure Compiler (code : X → Bits) (good yes : X → Prop) where
  build : Controller → X
  printer : Words controllerCode (fun c => code (build c))
  promise : ∀ c, good (build c)
  correct : ∀ c, Queue.acceptsQueue c.machine ↔ yes (build c)

variable (a : Compiler code good yes)
include a

theorem Compiler.reduction (M : Machine) :
    ∃ F : Bits → X, Words (cells truth) (fun x => code (F x)) ∧
      ∀ x, good (F x) ∧ (Stops M x true ↔ yes (F x)) := by
  obtain ⟨p,h⟩ := simulate M true
  obtain ⟨c,q⟩ := to_queue p
  let input := fun w : Bits => preload c (frame (bits (cells truth w)))
  have v : Builds (cells truth) (fun w => controllerCode (input w)) :=
    build_preload _ (fun _ => c) _ (Builds.const _ _) (Builds.input _).frame_bits
  refine ⟨fun w => a.build (input w),a.printer.along input v,fun w => ⟨a.promise _,?_⟩⟩
  exact (h w).symm.trans ((q _).trans
    ((preload_iff c _).symm.trans (a.correct (input w))))

theorem Compiler.self (M : Machine) (b : Bool) :
    ∃ z, good z ∧ (Stops M (code z) b ↔ yes z) := by
  obtain ⟨p,h⟩ := simulate M b
  let loaded := fun c => preload c (frame (bits (controllerCode c)))
  have v : Builds controllerCode (fun c => controllerCode (loaded c)) :=
    build_preload _ id _ (Builds.input _) (Builds.input _).frame_bits
  obtain ⟨q,k⟩ := afterPrinter (a.printer.along loaded v) p
  obtain ⟨c,u⟩ := to_queue q
  exact ⟨a.build (loaded c),a.promise _,
    (h _).symm.trans ((k c).symm.trans ((u _).trans
      ((preload_iff c _).symm.trans (a.correct _))))⟩

theorem Compiler.undecidable (M : Machine) :
    ¬ ∀ z, good z → DecidesAt M (code z) (yes z) := by
  obtain ⟨z,r,h⟩ := a.self M false
  exact fun v => no_negation ((rejects_iff (v z r)).symm.trans h)

theorem Compiler.negative_unrecognizable (M : Machine) :
    ¬ ∀ z, good z → (Stops M (code z) true ↔ ¬ yes z) := by
  obtain ⟨z,r,h⟩ := a.self M true
  exact fun v => no_negation ((v z r).symm.trans h)

end Matching.Adversary.Run
