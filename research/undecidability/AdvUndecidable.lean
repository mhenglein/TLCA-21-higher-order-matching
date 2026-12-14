import AdvTape
import AdvTreeBits
import AdvMulti

/-! # Self-application and the direct undecidability theorem -/

/-! A direct diagonal with finite syntax. A program for the negative
instances would yield a controller accepting its own code precisely
when it does not accept that code. -/
namespace Matching.Adversary.Run

open Source
open Arena.Code (PureInput PureSolvable instanceOf)
variable {I : Type} {s : I → Tree} {c : I → Controller} {p : Prog}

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

theorem universal_matching (p : Prog) :
    ∃ F : Tree → Problem, Words id (fun x => output (F x)) ∧
      ∀ x, Restricted (F x) ∧ (Accepts p x ↔ Solvable (F x)) ∧
        (Accepts p x ↔ PureSolvable (F x)) := by
  obtain ⟨c,h⟩ := to_queue p
  refine ⟨instanceAt c,?_,fun x => ⟨restrictedAt c x,
    (h x).trans (accepts_iff c x),(h x).trans (pure_accepts_iff c x)⟩⟩
  exact outputProgram (q := instanceAt c)
    (buildsAt (c := fun _ => c) (Builds.const _ _) (Builds.input _))

theorem fixed_point (p : Prog) :
    ∃ c : Controller, Accepts p (Print.encode (selfInstance c)) ↔ Solvable (selfInstance c) := by
  obtain ⟨q,k⟩ := afterPrinter selfPrinter p
  obtain ⟨c,h⟩ := to_queue q
  exact ⟨c,(k c).symm.trans ((h _).trans (accepts_iff _ _))⟩

theorem diagonal (p : Prog) :
    ∃ P : Problem, Restricted P ∧
      (Accepts p (cells truth (output P)) ↔ Solvable P) ∧
      (PureSolvable P ↔ Solvable P) := by
  obtain ⟨q,k⟩ := afterPrinter prefixProgram p
  obtain ⟨c,h⟩ := fixed_point q
  refine ⟨selfInstance c,restrictedAt _ _,(k _).symm.trans h,?_⟩
  exact (pure_accepts_iff _ _).symm.trans (accepts_iff _ _)

theorem no_negation {Q : Prop} (h : ¬Q ↔ Q) : False :=
  let a : ¬Q := fun b => h.mpr b b
  a (h.mp a)

theorem no_reject (p : Prog) :
    ¬ ∀ P, Restricted P → (Accepts p (cells truth (output P)) ↔ ¬ Solvable P) := by
  obtain ⟨P,r,h,_⟩ := diagonal p
  exact fun a => no_negation ((a P r).symm.trans h)

theorem no_pure_reject (p : Prog) :
    ¬ ∀ P, Restricted P → (Accepts p (cells truth (output P)) ↔ ¬ PureSolvable P) := by
  obtain ⟨P,r,h,e⟩ := diagonal p
  exact fun a => no_negation ((a P r).symm.trans (h.trans e.symm))

theorem no_open_reject (p : Prog) :
    ¬ ∀ P, Restricted P → (Accepts p (cells truth (output P)) ↔ ¬ OpenSolvable P) := by
  obtain ⟨P,r,h,_⟩ := diagonal p
  exact fun a => no_negation ((a P r).symm.trans (h.trans (Matching.open_iff _).symm))

end Matching.Adversary.Run

/-! Higher-order βη-matching has no tape decider. In fact every
machine has a restricted instance where it reaches its no state
exactly if the problem has a solution. -/
namespace Matching.Adversary.Run

open Source
open Arena.Code (PureInput PureSolvable instanceOf)
variable {I : Type} {s : I → Tree} {c : I → Controller} {p : Prog}
open Tape (Machine Stops DecidesAt simulate rejects_iff)

theorem machine_reduction (M : Machine) :
    ∃ F : Source.Bits → Problem, Words (cells truth) (fun x => output (F x)) ∧
      ∀ x, Restricted (F x) ∧ (Stops M x true ↔ Solvable (F x)) ∧
        (Stops M x true ↔ PureSolvable (F x)) := by
  obtain ⟨p,h⟩ := simulate M true
  obtain ⟨f,v,b⟩ := universal_matching p
  refine ⟨fun x => f (cells truth x),v.restrict (cells truth),?_⟩
  intro x
  obtain ⟨r,s,t⟩ := b (cells truth x)
  exact ⟨r,(h x).symm.trans s,(h x).symm.trans t⟩

theorem machine_diagonal (M : Machine) :
    ∃ P, Restricted P ∧ (Stops M (output P) false ↔ Solvable P) ∧
      (PureSolvable P ↔ Solvable P) := by
  obtain ⟨p,h⟩ := simulate M false
  obtain ⟨P,r,j,k⟩ := diagonal p
  exact ⟨P,r,(h _).symm.trans j,k⟩

theorem undecidable (M : Machine) :
    ¬ ∀ P, Restricted P → DecidesAt M (output P) (Solvable P) := by
  obtain ⟨P,r,d,_⟩ := machine_diagonal M
  exact fun v => no_negation ((rejects_iff (v P r)).symm.trans d)

theorem no_decider (M : Machine) : ¬ ∀ P, DecidesAt M (output P) (Solvable P) :=
  fun v => undecidable M (fun P _ => v P)

theorem pure_undecidable (M : Machine) :
    ¬ ∀ P, Restricted P → DecidesAt M (output P) (PureSolvable P) := by
  obtain ⟨P,r,d,t⟩ := machine_diagonal M
  exact fun v => no_negation ((rejects_iff (v P r)).symm.trans (d.trans t.symm))

theorem open_undecidable (M : Machine) :
    ¬ ∀ P, Restricted P → DecidesAt M (output P) (OpenSolvable P) := by
  obtain ⟨P,r,d,_⟩ := machine_diagonal M
  exact fun v => no_negation
    ((rejects_iff (v P r)).symm.trans (d.trans (Matching.open_iff _).symm))

theorem negative_unrecognizable (M : Machine) :
    ¬ ∀ P, Restricted P → (Stops M (output P) true ↔ ¬ Solvable P) := by
  obtain ⟨p,h⟩ := simulate M true
  exact fun v => no_reject p (fun P r => (h _).trans (v P r))

def Language (w : Source.Bits) :=
  ∃ P, readProblem w = some P ∧ Solvable P

def RestrictedLanguage (w : Source.Bits) :=
  ∃ P, readProblem w = some P ∧ Restricted P ∧ Solvable P

theorem language_undecidable (M : Machine) :
    ¬ ∀ w, DecidesAt M w (Language w) := by
  intro h
  apply no_decider M
  intro P
  simpa [Language,read_output] using h (output P)

theorem restricted_language_undecidable (M : Machine) :
    ¬ ∀ w, DecidesAt M w (RestrictedLanguage w) := by
  intro h
  apply undecidable M
  intro P k
  simpa [RestrictedLanguage,read_output,k] using h (output P)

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
