import AdvPrinter
import AdvDecode
import AdvBareWitness

/-! # The binary language and its exact decoding -/

/-! Given a controller and a tree, print the matching equation for the
controller on that tree. The tree can itself be the controller code. -/
namespace Matching.Adversary.Run

open Source
open Arena.Code (PureInput PureSolvable instanceOf)
variable {I : Type} {s : I → Tree} {c : I → Controller} {p : Prog}

def acceptsInput (c : Controller) (x : Tree) :=
  Queue.Runs c.machine c.machine.start (frame (bits x))

def instanceAt (c : Controller) (x : Tree) :=
  instanceOf (preload c (frame (bits x))).machine

def Restricted (P : Problem) : Prop :=
  PureInput P ∧ (∃ t, P.unknowns = [t] ∧ t.order = 8) ∧
    P.result = Arena.Code.Bundle Arena.Code.Target ∧ P.result.order = 7

theorem buildsAt {x : I → Tree} (a : Builds s (fun i => controllerCode (c i)))
    (h : Builds s x) :
    Builds s (fun i => Print.encode (instanceAt (c i) (x i))) :=
  Print.bInstance (c := fun i => preload (c i) (frame (bits (x i))))
    (build_preload s c _ a h.frame_bits)

theorem restrictedAt (c : Controller) (x : Tree) : Restricted (instanceAt c x) := by
  obtain ⟨a,b,d,e⟩ := Arena.Code.one_unknown (preload c (frame (bits x))).machine
  exact ⟨Arena.Code.pure_input _,⟨_,a,b⟩,d,e⟩

theorem accepts_iff (c : Controller) (x : Tree) :
    acceptsInput c x ↔ Solvable (instanceAt c x) :=
  (preload_iff _ _).symm.trans (Arena.Code.reduction _)

theorem pure_accepts_iff (c : Controller) (x : Tree) :
    acceptsInput c x ↔ PureSolvable (instanceAt c x) :=
  (preload_iff _ _).symm.trans (Arena.Code.pure_reduction _)

def selfInstance (c : Controller) := instanceAt c (controllerCode c)

theorem selfPrinter : Builds controllerCode (fun c => Print.encode (selfInstance c)) :=
  buildsAt (c := id) (Builds.input controllerCode) (Builds.input controllerCode)

def Accepts (p : Prog) (x : Tree) := ∃ t, Eval p x t

theorem afterPrinter {f : I → Tree} (a : Builds s f) (p : Prog) :
    ∃ q : Prog, ∀ i, Accepts q (s i) ↔ Accepts p (f i) := by
  obtain ⟨r,h⟩ := a
  refine ⟨.seq r p, fun i => ⟨?_,?_⟩⟩
  · rintro ⟨v,u,e,b⟩
    exact ⟨v,(h i).eq e ▸ b⟩
  · rintro ⟨v,b⟩
    exact ⟨v,f i,(h i).out,b⟩

end Matching.Adversary.Run

/-! Conventional prefix notation for the public decision problem.
A leaf is 0. A binary node is 1 followed by its two subtrees.
The compiler's escaped queue representation remains internal. -/
namespace Matching.Adversary.Run

open Source
open Arena.Code (PureInput PureSolvable instanceOf)
variable {I : Type} {s : I → Tree} {c : I → Controller} {p : Prog}

def prefixBits : Tree → Source.Bits
  | .nil => [false]
  | .node u v => true :: (prefixBits u ++ prefixBits v)

def parseTree : Nat → Source.Bits → Option (Tree × Source.Bits)
  | 0, _ => none
  | _+1, [] => none
  | _+1, false :: w => some (.nil,w)
  | n+1, true :: w => do
      let (l,v) ← parseTree n w
      let (r,u) ← parseTree n v
      return (.node l r,u)

theorem parse_prefix (x : Tree) (w : Source.Bits) (n : Nat)
    (h : (prefixBits x).length ≤ n) :
    parseTree n (prefixBits x ++ w) = some (x,w) := by
  induction x generalizing w n with
  | nil =>
    cases n with
    | zero => simp [prefixBits] at h
    | succ => rfl
  | node x y l r =>
    cases n with
    | zero => simp [prefixBits] at h
    | succ n =>
      simp only [prefixBits,List.length_cons,List.length_append] at h
      simp [prefixBits,List.append_assoc,parseTree,l _ n (by omega),r _ n (by omega)]

def output (P : Problem) : Source.Bits := prefixBits (Print.encode P)

def readProblem (w : Source.Bits) : Option Problem := do
  let (x,[]) ← parseTree w.length w | none
  Print.canonicalRead x

theorem read_output (P : Problem) : readProblem (output P) = some P := by
  have v := parse_prefix (Print.encode P) [] _ (Nat.le_refl _)
  rw [List.append_nil] at v
  simp [readProblem,output,v,Print.canonicalRead_encode]

theorem parse_sound {n : Nat} {w z : Source.Bits} {x : Tree}
    (h : parseTree n w = some (x,z)) : w = prefixBits x ++ z := by
  induction n generalizing w z x with
  | zero => simp [parseTree] at h
  | succ n ih =>
    rcases w with _|⟨b,w⟩
    · simp [parseTree] at h
    cases b
    · simp only [parseTree,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · rw [parseTree] at h
      cases p : parseTree n w with
      | none => simp [p] at h
      | some q =>
        obtain ⟨l,v⟩ := q
        cases u : parseTree n v with
        | none => simp [p,u] at h
        | some q =>
          obtain ⟨r,s⟩ := q
          simp [p,u] at h
          obtain ⟨rfl,rfl⟩ := h
          simp [prefixBits,ih p,ih u]

theorem read_iff {P : Problem} {w : Source.Bits} :
    readProblem w = some P ↔ output P = w := by
  constructor
  · intro h
    unfold readProblem at h
    cases v : parseTree w.length w with
    | none => simp [v] at h
    | some z =>
      rcases z with ⟨x,_|⟨b,l⟩⟩
      · have k : Print.canonicalRead x = some P := by simpa [v] using h
        cases e : Print.read x with
        | none => simp [Print.canonicalRead,e] at k
        | some q =>
          by_cases a : Print.encode q = x
          · simp [Print.canonicalRead,e,a] at k
            subst q
            exact (congrArg prefixBits a).trans (by simpa using (parse_sound v).symm)
          · simp [Print.canonicalRead,e,a] at k
      · simp [v] at h
  · rintro rfl
    exact read_output _

theorem output_injective : Function.Injective output :=
  fun {_ _} h => Option.some.inj ((read_output _).symm.trans
    ((congrArg readProblem h).trans (read_output _)))

theorem prefixProgram : Words id prefixBits := by
  apply Builds.treeRec (fun x => cells truth (prefixBits x))
  let f := fun j : Tree × Tree =>
    Tree.node (cells truth (prefixBits j.1)) (cells truth (prefixBits j.2))
  have l : Words f (fun j => prefixBits j.1) := (Builds.input f).left
  have r : Words f (fun j => prefixBits j.2) := (Builds.input f).right
  exact (Bit.fixed f true).node (l.append r)

theorem outputProgram {q : I → Problem} (h : Builds s (fun i => Print.encode (q i))) :
    Words s (fun i => output (q i)) :=
  prefixProgram.along (fun i => Print.encode (q i)) h

end Matching.Adversary.Run
