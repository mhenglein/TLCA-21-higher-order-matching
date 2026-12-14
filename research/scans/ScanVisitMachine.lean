import ScanVisitChallenge

namespace Matching.Scan.Visit

open HOM.Computability (Data Eval Effective)
open HOM.Computability.Alphabet (inputCode)
open HOM.Computability.Printing (bitsCode Bits)
open HOM.Computability.Diagonal (selfCards self_iff effective_cards reverseAnswer reverse_iff)
open HOM.PCP (Input reduce Solution)
open MachineDiagonal (Program Finishes initial)

def Realizable (m : HOM.Matching) :=
  ∃ t : Body (kind m.parameters), Long t ∧ SolvesRows m t

theorem realization (m : HOM.Matching) : Realizable m ↔ Solvable (compile m) := by
  refine ⟨?_,has_body m⟩
  rintro ⟨t,_,s⟩
  exact ⟨_,(joint _ _).mp s⟩

/-- A machine sees the original ordered list of rows in Tsukada's
encoding. All other inputs are outside the promise. -/
theorem no_realization_machine (d : Program) :
    ¬ ∀ p, ∃ out, Finishes d.code (initial d.statesMinusOne d.extraSymbols (raw p)) out ∧
      (out.scan = MachineDiagonal.yes d.extraSymbols ↔ Realizable (reduce p)) := by
  intro h
  obtain ⟨c,q⟩ := HOM.Computability.MachineSimulation.simulate d
  obtain ⟨f,g⟩ := HOM.Computability.PCPPrinter.effective
  apply HOM.Computability.Diagonal.no_pcp_program (.seq f c)
  intro p
  obtain ⟨out,run,s⟩ := h p
  exact ⟨_,.seq (g p) (q _ _ run),beq_iff_eq.trans
    (s.trans ((realization _).trans (reduction p).symm))⟩

/-- The program gets a single equation or the literal list of demands.
At one table, even a single halting run gives an underestimate. -/
theorem bad_run {write : Input → Bits} (w : Effective inputCode bitsCode write)
    (d : Program) (read : Tape.Final d → Nat)
    (r : Effective HOM.Computability.MachineSimulation.cfg Data.nat read) :
    ∃ p, ∀ out, Finishes d.code (initial d.statesMinusOne d.extraSymbols (write p)) out →
      Solvable (instanceOf p) ∧ Hard (reduce p) (read out) := by
  obtain ⟨k,e⟩ := tools w
  obtain ⟨a,s⟩ := Tape.simulate_all d
  obtain ⟨b,t⟩ := r
  exact ⟨challenge k (.seq a b), fun out y => defeat e _ _ (.seq (s _ _ y) (t out))⟩

theorem bad_group (d : Program) (h : ∀ p, ∃ out,
    Finishes d.code (initial d.statesMinusOne d.extraSymbols (raw p)) out) :
    ∃ p out, Finishes d.code (initial d.statesMinusOne d.extraSymbols (raw p)) out ∧
      Solvable (instanceOf p) ∧ Hard (reduce p) (Tape.numeral out) := by
  obtain ⟨p,r⟩ := bad_run (write := raw) HOM.Computability.PCPPrinter.effective d _
    (Tape.numeral_eff _ _)
  obtain ⟨out,k⟩ := h p
  exact ⟨p,out,k,r _ k⟩

end Matching.Scan.Visit
