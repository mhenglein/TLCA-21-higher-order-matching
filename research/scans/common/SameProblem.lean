import ScanLimitEstimate
import AdvUndecidable

/-! Compare two presentations of the decision problem, including malformed
strings. Neither undecidability proof uses the translations below. -/
namespace Matching.Common

open Adversary

theorem scan_read_iff {w : List Bool} {q : Problem} :
    Scan.read w = some q ↔ Scan.bits q = w := by
  constructor
  · intro h
    simp only [Scan.read, bind, Option.bind] at h
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    cases h
    assumption
  · rintro rfl
    exact Scan.read_bits q

def toQueue (w : List Bool) : List Bool :=
  match Scan.read w with
  | none => []
  | some q => Run.output q

def toScan (w : List Bool) : List Bool :=
  match Run.readProblem w with
  | none => []
  | some q => Scan.bits q

theorem queue_decode (w : List Bool) : Run.readProblem (toQueue w) = Scan.read w := by
  unfold toQueue
  cases Scan.read w with
  | none => rfl
  | some q => exact Run.read_output q

theorem scan_decode (w : List Bool) : Scan.read (toScan w) = Run.readProblem w := by
  unfold toScan
  cases Run.readProblem w with
  | none => rfl
  | some q => exact Scan.read_bits q

theorem queue_roundtrip {w : List Bool} {q : Problem} (e : Run.readProblem w = some q) :
    toQueue (toScan w) = w := by
  unfold toQueue
  rw [scan_decode, e]
  exact Run.read_iff.mp e

theorem scan_roundtrip {w : List Bool} {q : Problem} (e : Scan.read w = some q) :
    toScan (toQueue w) = w := by
  unfold toScan
  rw [queue_decode, e]
  exact scan_read_iff.mp e

theorem as_queue (w : List Bool) : Run.Language (toQueue w) ↔ Scan.Language w := by
  simp only [Run.Language, Scan.Language, queue_decode]

theorem as_scan (w : List Bool) : Scan.Language (toScan w) ↔ Run.Language w := by
  simp only [Scan.Language, Run.Language, scan_decode]

/-- The queue diagonal supplies a well-formed problem even when
the expected answer is specified by the other parser. -/
theorem diagonal (m : Run.Tape.Machine) :
    ∃ q : Problem, Run.Restricted q ∧
      (Run.Tape.Stops m (Run.output q) false ↔ Scan.Language (Scan.bits q)) := by
  obtain ⟨q,r,h,_⟩ := Run.machine_diagonal m
  exact ⟨q,r,h.trans (Scan.language_bits q).symm⟩

/-- The fixed nonterminating instance lies outside both positive
languages. Both parsers return the same problem. -/
theorem permanent :
    ∃ q : Problem, Scan.Fifth q ∧
      Run.readProblem (toQueue (Scan.bits q)) = some q ∧
      Scan.read (toScan (Run.output q)) = some q ∧
      ¬ Scan.Language (Scan.bits q) ∧ ¬ Run.Language (Run.output q) ∧
      ∀ n, OneWorld.stage q n = none := by
  obtain ⟨q,f,h,u,_⟩ := Scan.Limit.never_stops
  exact ⟨q,f,(queue_decode _).trans (Scan.read_bits _),
    (scan_decode _).trans (Run.read_output _),fun a => h ((Scan.language_bits _).mp a),
    by simpa [Run.Language, Run.read_output] using h,u⟩

end Matching.Common
