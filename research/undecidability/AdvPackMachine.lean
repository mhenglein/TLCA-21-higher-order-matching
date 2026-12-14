import AdvCompile
import AdvPrintFixed

/-! A literal fixed target of order three for the independent proof. -/
namespace Matching.Adversary.Run.Packed

open Source Arena.Code
open Tape (Machine Stops DecidesAt)

theorem print_matching : Words controllerCode (fun c => output (Pack.fixed c.machine)) :=
  @outputProgram Controller controllerCode (fun c => Pack.fixed c.machine)
    (@Print.bPackedInstance Controller controllerCode (fun c => c) (Builds.input controllerCode))

def matchingCompiler : Compiler output Pack.Restricted Solvable where
  build c := Pack.fixed c.machine
  printer := print_matching
  promise _ := Pack.fixed_shape _
  correct _ := Pack.fixed_reduction _

def pureCompiler : Compiler output Pack.Restricted PureSolvable where
  build := matchingCompiler.build
  printer := matchingCompiler.printer
  promise := matchingCompiler.promise
  correct c := Pack.pure_fixed c.machine

theorem reduction (M : Machine) :
    ∃ F : Bits → Problem, Words (cells truth) (fun w => output (F w)) ∧
      ∀ w, Pack.Restricted (F w) ∧ (Stops M w true ↔ Solvable (F w)) :=
  matchingCompiler.reduction M

theorem diagonal (M : Machine) :
    ∃ P, Pack.Restricted P ∧ (Stops M (output P) false ↔ Solvable P) :=
  matchingCompiler.self M false

theorem undecidable (M : Machine) :
    ¬ ∀ P, Pack.Restricted P → DecidesAt M (output P) (Solvable P) :=
  matchingCompiler.undecidable M

theorem pure_undecidable (M : Machine) :
    ¬ ∀ P, Pack.Restricted P → DecidesAt M (output P) (PureSolvable P) :=
  pureCompiler.undecidable M

theorem open_undecidable (M : Machine) :
    ¬ ∀ P, Pack.Restricted P → DecidesAt M (output P) (OpenSolvable P) := by
  intro h
  apply undecidable M
  intro P k
  rw [← Matching.open_iff]
  exact h P k

theorem negative_unrecognizable (M : Machine) :
    ¬ ∀ P, Pack.Restricted P → (Stops M (output P) true ↔ ¬ Solvable P) :=
  matchingCompiler.negative_unrecognizable M

end Matching.Adversary.Run.Packed
