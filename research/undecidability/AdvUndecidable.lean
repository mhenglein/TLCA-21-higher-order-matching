import AdvTape
import AdvPrinter
import AdvDecode

/-! # The first queue equation and its binary language -/

/-! Given a controller and a tree, print the matching equation for the
controller on that tree. The tree can itself be the controller code. -/
namespace Matching.Adversary.Run

open Source
open Arena.Code (PureInput PureSolvable instanceOf)
variable {I : Type} {s : I → Tree} {c : I → Controller} {p : Prog}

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

/-! Higher-order βη-matching has no tape decider. In fact every
machine has a restricted instance where it reaches its no state
exactly if the problem has a solution. -/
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
