import AdvCompile
import AdvOriginPrint

/-! One head call and a single argument containing no unknowns. -/
namespace Matching.Adversary.Run.Sole

open Source Arena.Code
open Tape (Machine Stops DecidesAt)

theorem print_matching : Words controllerCode (fun c => output (Origin.single c.machine)) :=
  @outputProgram Controller controllerCode (fun c => Origin.single c.machine)
    (@Print.bSole Controller controllerCode (fun c => c) (Builds.input controllerCode))

def matchingCompiler : Compiler output Origin.Strict Solvable where
  build c := Origin.single c.machine
  printer := print_matching
  promise _ := Origin.single_shape _
  correct _ := Origin.single_reduction _

def pureCompiler : Compiler output Origin.Strict PureSolvable where
  build := matchingCompiler.build
  printer := matchingCompiler.printer
  promise := matchingCompiler.promise
  correct c := Origin.pure_single c.machine

theorem reduction (M : Machine) :
    ∃ F : Bits → Problem, Words (cells truth) (fun w => output (F w)) ∧
      ∀ w, Origin.Strict (F w) ∧ (Stops M w true ↔ Solvable (F w)) :=
  matchingCompiler.reduction M

theorem diagonal (M : Machine) :
    ∃ P, Origin.Strict P ∧ (Stops M (output P) false ↔ Solvable P) :=
  matchingCompiler.self M false

theorem undecidable (M : Machine) :
    ¬ ∀ P, Origin.Strict P → DecidesAt M (output P) (Solvable P) :=
  matchingCompiler.undecidable M

theorem pure_undecidable (M : Machine) :
    ¬ ∀ P, Origin.Strict P → DecidesAt M (output P) (PureSolvable P) :=
  pureCompiler.undecidable M

theorem open_undecidable (M : Machine) :
    ¬ ∀ P, Origin.Strict P → DecidesAt M (output P) (OpenSolvable P) := by
  intro h
  apply undecidable M
  intro P k
  rw [← Matching.open_iff]
  exact h P k

theorem negative_unrecognizable (M : Machine) :
    ¬ ∀ P, Origin.Strict P → (Stops M (output P) true ↔ ¬ Solvable P) :=
  matchingCompiler.negative_unrecognizable M

end Matching.Adversary.Run.Sole
