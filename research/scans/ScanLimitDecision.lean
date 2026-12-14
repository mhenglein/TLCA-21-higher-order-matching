import ScanLimitPromise

namespace Matching.Scan.Limit

open HOM.PCP (Input reduce Solution)
open HOM.Computability
open HOM.Computability.Alphabet (inputCode)
open HOM.Computability.Printing (bitsCode)

/-- All valid native seeds have a common winning assignment. -/
def Assured (q : Problem) :=
  Fifth q ∧ (∀ k, OneWorld.refutes q k ≠ true) ∧
    ∃ e : Assignment (frame q.rhs).Base q.unknowns,
      Rows.Wins q e ∧ Rows.Reads q e ∧ LimitTest.Universal q e

theorem assured (p : Input) (h : Full (reduce p)) : Assured (instanceOf p) := by
  obtain ⟨e,m,v⟩ := model_fixed _ h
  have w := matches_win m
  exact ⟨fifth _,model_survives p h,@e,w,Rows.read_of_win w,v⟩

/-- The promise holds on every output, including the negative cases. -/
theorem transfer : ∃ g : Input → Input,
    Effective inputCode bitsCode (fun p => Matching.Scan.bits (instanceOf (g p))) ∧
    ∀ p : Input, Assured (instanceOf (g p)) ∧
      (Solution p ↔ Solvable (instanceOf (g p))) := by
  obtain ⟨d,e,v⟩ := promised
  exact ⟨table d,eff_comp (g := fun p => Matching.Scan.bits (instanceOf p)) e effective,
    fun p => ⟨assured _ (v p).1,(v p).2.trans (reduction _)⟩⟩

theorem no_machine_full (d : MachineDiagonal.Program) :
    ¬ ∀ p, Full (reduce p) → Answers d (instanceOf p) := by
  intro h
  obtain ⟨m,print,eq⟩ := promised
  obtain ⟨c,s⟩ := MachineSimulation.simulate d
  obtain ⟨w,a⟩ := eff_comp print effective
  apply Diagonal.no_pcp_program (.seq w c)
  intro p
  obtain ⟨out,e,r⟩ := h _ (eq p).1
  exact ⟨_,.seq (a p) (s _ _ e),beq_iff_eq.trans
    (r.trans ((reduction _).symm.trans (eq p).2.symm))⟩

theorem no_machine_assured (d : MachineDiagonal.Program) :
    ¬ ∀ q, Assured q → Answers d q :=
  fun h => no_machine_full d (fun p v => h _ (assured p v))

theorem no_realization_full (d : MachineDiagonal.Program) :
    ¬ ∀ p, Full (reduce p) → ∃ out, MachineDiagonal.Finishes d.code
        (MachineDiagonal.initial d.statesMinusOne d.extraSymbols (Visit.raw p)) out ∧
      (out.scan = MachineDiagonal.yes d.extraSymbols ↔ Visit.Realizable (reduce p)) := by
  intro h
  obtain ⟨m,print,eq⟩ := promised
  obtain ⟨c,s⟩ := MachineSimulation.simulate d
  obtain ⟨w,a⟩ := eff_comp print PCPPrinter.effective
  apply Diagonal.no_pcp_program (.seq w c)
  intro p
  obtain ⟨out,e,r⟩ := h _ (eq p).1
  exact ⟨_,.seq (a p) (s _ _ e),beq_iff_eq.trans
    (r.trans ((Visit.realization _).trans ((reduction _).symm.trans (eq p).2.symm)))⟩

end Matching.Scan.Limit
