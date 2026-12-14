import ScanNoWidth

namespace Matching.Scan.Tape

open HOM.Computability (Data Eval Effective eff_const eff_cond eff_succ
  eff_snd eff_first eff_second pairCode unitCode)
open HOM.Computability.MachineSimulation
open HOM.Computability.Printing (bitsCode eff_foldr)
open MachineDiagonal (Program Finishes initial yes)
open TapeMachine (Config step)
open HOM.PCP (Input)

/- Adapted from T. Tsukada, hom-lean, Computability/MachineSimulation.lean,
CC BY 4.0. Keep the final configuration in place of the yes/no projection. -/
theorem simulate_all (d : Program) : ∃ c : HOM.Computability.Code, ∀ w out,
    Finishes d.code (initial d.statesMinusOne d.extraSymbols w) out →
    Eval c (bitsCode w) (cfg out) := by
  obtain ⟨guard,hg⟩ := running_eff d.code
  obtain ⟨body,hb⟩ := advance_eff d.code
  obtain ⟨init,hi⟩ := initial_eff d.statesMinusOne d.extraSymbols
  refine ⟨.seq init (.loop guard body),?_⟩
  have go {s t} (h : Finishes d.code s t) : Eval (.loop guard body) (cfg s) (cfg t) := by
    induction h with
    | @done s hs =>
      have e : TapeMachine.lookup d.code s.state s.scan = none := by simpa [step] using hs
      exact .done (by simpa [running,e,Data.bit] using hg s)
    | @more s u t hs _ ih =>
      cases e : TapeMachine.lookup d.code s.state s.scan with
      | none => simp [step,e] at hs
      | some i =>
        exact .more (a := .nil) (b := .nil) (by simpa [running,e,Data.bit,Data.yes] using hg s)
          (by simpa [advance,hs] using hb s) ih
  exact fun w _ r => .seq (hi w) (go r)

abbrev Final (d : Program) := Config (d.statesMinusOne+1) (d.extraSymbols+2)

/-- Any effective numerical interpretation of the final tape is allowed. -/
theorem no_output (d : Program) (read : Final d → Nat) (r : Effective cfg Data.nat read) :
    ¬ ∀ p : Input, ∃ out,
      Finishes d.code (initial d.statesMinusOne d.extraSymbols (bits (instanceOf p))) out ∧
      (Solvable (instanceOf p) → Live.ExistsWidth (instanceOf p) (read out)) := by
  intro h
  obtain ⟨c,v⟩ := simulate_all d
  obtain ⟨b,w⟩ := r
  apply no_width_image (.seq c b)
  intro p
  obtain ⟨t,a,g⟩ := h p
  exact ⟨_,.seq (v _ _ a) (w t),g⟩

def numeral {n k : Nat} (s : Config n (k+2)) : Nat :=
  s.right.foldr (fun t x => if t == yes k then x+1 else 0) 0

theorem numeral_eff (n k : Nat) : Effective (@cfg n (k+2)) Data.nat numeral := by
  have pair := eff_snd unitCode (pairCode Data.nat (@finCode (k+3)))
  have isMark := eqFin (eff_second pair) (eff_const _ _ (yes k))
  have more := eff_cond isMark (eff_succ (eff_first pair)) (eff_const _ _ 0)
  exact eff_foldr (op := fun _ t x => if t == yes k then x+1 else 0)
    unitCode finCode Data.nat more (HOM.Computability.MachineSimulation.right n (k+2)) (eff_const _ _ 0) (eff_const _ _ ())

/-- Read the run of twos immediately to the right of the head in unary.
No tape machine can always return a sufficient width, even on the image. -/
theorem no_machine_width (d : Program) :
    ¬ ∀ p : Input, ∃ out,
      Finishes d.code (initial d.statesMinusOne d.extraSymbols (bits (instanceOf p))) out ∧
      (Solvable (instanceOf p) → Live.ExistsWidth (instanceOf p) (numeral out)) :=
  no_output d _ (numeral_eff _ _)

end Matching.Scan.Tape
