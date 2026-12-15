import QFPrinter
import QFOccurrences
import QFRecover
import AdvTape

/-! # Tape-machine consequences, with the project's own queue compiler

The code is the public prefix notation Run.output. The input promise
only constrains the two terms and their context. No restriction on
the order of arbitrary solutions enters the main statement.
-/

namespace Matching.Adversary.Five

open Source (Bits)
open Run (Compiler output Words cells truth)
open Run.Tape (Machine Stops DecidesAt)

def compiler : Compiler output Restricted Solvable where
  build c := equation c.machine
  printer := print_equation
  promise c := shape c.machine
  correct c := reduction c.machine

def pureCompiler : Compiler output Restricted PureSolvable where
  build := compiler.build
  printer := compiler.printer
  promise := compiler.promise
  correct c := pure_reduction c.machine

def openCompiler : Compiler output Restricted OpenSolvable where
  build := compiler.build
  printer := compiler.printer
  promise := compiler.promise
  correct c := open_reduction c.machine

theorem tape_reduction (D : Machine) :
    ∃ f : Bits → Problem, Words (cells truth) (fun w => output (f w)) ∧
      ∀ w, Restricted (f w) ∧ (Stops D w true ↔ Solvable (f w)) :=
  compiler.reduction D

theorem diagonal (D : Machine) :
    ∃ P, Restricted P ∧ (Stops D (output P) false ↔ Solvable P) :=
  compiler.self D false

theorem undecidable (D : Machine) :
    ¬ ∀ P, Restricted P → DecidesAt D (output P) (Solvable P) :=
  compiler.undecidable D

theorem open_undecidable (D : Machine) :
    ¬ ∀ P, Restricted P → DecidesAt D (output P) (OpenSolvable P) :=
  openCompiler.undecidable D

theorem pure_undecidable (D : Machine) :
    ¬ ∀ P, Restricted P → DecidesAt D (output P) (PureSolvable P) :=
  pureCompiler.undecidable D

theorem negative_unrecognizable (D : Machine) :
    ¬ ∀ P, Restricted P → (Stops D (output P) true ↔ ¬ Solvable P) :=
  compiler.negative_unrecognizable D

end Matching.Adversary.Five
