import ScanSignature
import Computability.Diagonal
import Computability.MachineSimulation

namespace Matching.Scan

open HOM.Computability (Data Eval)
open HOM.Computability.Printing (bitsCode)
open MachineDiagonal (Program Finishes initial yes)
open HOM.PCP (Input)

def Answers (d : Program) (q : Problem) :=
  ∃ out, Finishes d.code (initial d.statesMinusOne d.extraSymbols (bits q)) out ∧
    (out.scan = yes d.extraSymbols ↔ Solvable q)

theorem no_program (c : HOM.Computability.Code) :
    ¬ ∀ p : Input, ∃ b, Eval c (bitsCode (bits (instanceOf p))) (Data.bit b) ∧
      (b = true ↔ Solvable (instanceOf p)) := by
  intro h
  obtain ⟨printer,e⟩ := effective
  apply HOM.Computability.Diagonal.no_pcp_program (.seq printer c)
  intro p
  obtain ⟨b,v,k⟩ := h p
  exact ⟨b,.seq (e p) v,k.trans (reduction p).symm⟩

/-- Even on the image of the reduction, no tape machine can halt
with the correct answer for every single equation. -/
theorem no_machine_on_image (d : Program) : ¬ ∀ p, Answers d (instanceOf p) := by
  intro h
  obtain ⟨c,sim⟩ := HOM.Computability.MachineSimulation.simulate d
  apply no_program c
  intro p
  obtain ⟨out,run,ans⟩ := h p
  exact ⟨out.scan == yes d.extraSymbols,sim _ out run,beq_iff_eq.trans ans⟩

theorem fifth_undecidable (d : Program) : ¬ ∀ q, Fifth q → Answers d q :=
  fun h => no_machine_on_image d (fun _ => h _ (fifth _))

theorem undecidable (d : Program) : ¬ ∀ q, Answers d q :=
  fun h => fifth_undecidable d (fun q _ => h q)

theorem no_machine (d : Program) : ¬ HOM.BinarySyntax.DecidesLanguage d Language := by
  intro h
  apply undecidable d
  intro q
  obtain ⟨out,run,ans⟩ := h (bits q)
  exact ⟨out,run,ans.trans (language_bits _)⟩

end Matching.Scan
