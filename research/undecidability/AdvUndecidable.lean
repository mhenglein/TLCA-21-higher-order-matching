import AdvDiagonal
import AdvTapeSim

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
