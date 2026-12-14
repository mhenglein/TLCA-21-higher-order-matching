import ScanLimitDecision

namespace Matching.Scan.Limit

open HOM.PCP (Input reduce Solution)
open HOM.Computability
open HOM.Computability.Alphabet (inputCode)
open HOM.Computability.Printing (bitsCode)

theorem no_short_full (c : Pr) :
    ¬ ∀ p, Full (reduce p) →
      ∃ n, Eval c (inputCode p) (Data.nat n) ∧ (Solution p → Short p n) := by
  intro h
  obtain ⟨d,⟨w,work⟩,v⟩ := promised
  obtain ⟨check,run⟩ := Bounded.search_eff
  apply Diagonal.no_pcp_program (.seq w (.seq (.pair .input c) check))
  intro p
  obtain ⟨n,e,q⟩ := h _ (v p).1
  exact ⟨_,.seq (work p) (.seq (.pair .input e) (run (_,n))),
    (Bounded.search_iff _ _).trans
      (Iff.trans ⟨Short.solution,q⟩ (v p).2.symm)⟩

theorem no_width_full (c : Pr) :
    ¬ ∀ p, Full (reduce p) → BoundAt c (instanceOf p) := by
  intro h
  obtain ⟨w,v⟩ := effective
  apply no_short_full (.seq w c)
  intro p z
  obtain ⟨n,r,g⟩ := h p z
  exact ⟨n,.seq (v _) r,fun s => Track.short _ (g ((reduction p).mp s))⟩

theorem no_width_assured (c : Pr) : ¬ ∀ q, Assured q → BoundAt c q :=
  fun h => no_width_full c (fun p v => h _ (assured p v))

/-- The estimator must return a numeral on every fully passing system,
even when there is no syntactic solution. One positive sample needs
more width than its estimate. -/
theorem hard_full {print : Input → List Bool} (e : Effective inputCode bitsCode print)
    (c : Pr) (h : ∀ p, Full (reduce p) → ∃ n, Eval c (bitsCode (print p)) (Data.nat n)) :
    ∃ p n, Full (reduce p) ∧ Eval c (bitsCode (print p)) (Data.nat n) ∧
      Solvable (instanceOf p) ∧ Visit.Hard (reduce p) n := by
  obtain ⟨w,v⟩ := e
  apply Classical.byContradiction
  intro fail
  apply no_short_full (.seq w c)
  intro p z
  obtain ⟨n,r⟩ := h p z
  refine ⟨n,.seq (v _) r,?_⟩
  intro s
  apply Classical.byContradiction
  intro miss
  have y := (reduction p).mp s
  exact fail ⟨p,n,z,r,y,Visit.hard _ y (fun k => miss (Track.short p k))⟩

theorem no_tape_bound (d : MachineDiagonal.Program) (read : Tape.Final d → Nat)
    (r : Effective MachineSimulation.cfg Data.nat read) :
    ¬ ∀ q : Problem, Assured q → ∃ out, MachineDiagonal.Finishes d.code
        (MachineDiagonal.initial d.statesMinusOne d.extraSymbols (Matching.Scan.bits q)) out ∧
      (Solvable q → Live.ExistsWidth q (read out)) := by
  intro h
  obtain ⟨a,s⟩ := Tape.simulate_all d
  obtain ⟨b,t⟩ := r
  apply no_width_assured (.seq a b)
  intro q g
  obtain ⟨out,f,v⟩ := h q g
  exact ⟨_,.seq (s _ _ f) (t _),v⟩

end Matching.Scan.Limit
