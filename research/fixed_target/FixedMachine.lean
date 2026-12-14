import FixedOutput
import ScanMachine

/-! A tape machine need only work on the printed instances. There is
also no finite tree program that halts exactly on their negative cases. -/
namespace Matching.Fixed

open HOM.Computability (Data Eval Effective)
open HOM.Computability.Printing (Bits bitsCode)
open HOM.Computability.Alphabet (inputCode)
open HOM.Computability.Diagonal (effective_cards selfCards self_iff no_pcp_program)
open HOM.PCP (Input Solution)
open MachineDiagonal (Program Finishes initial yes)
open HOM.BinarySyntax (DecidesLanguage)

abbrev Algorithm := HOM.Computability.Code

def DecidesAt (d : Program) (w : Bits) (P : Prop) :=
  ∃ out, Finishes d.code (initial d.statesMinusOne d.extraSymbols w) out ∧
    (out.scan = yes d.extraSymbols ↔ P)

theorem no_machine {w : Input → Bits} {P : Input → Prop}
    (eff : Effective inputCode bitsCode w) (ok : ∀ p, Solution p ↔ P p)
    (d : Program) : ¬ ∀ p, DecidesAt d (w p) (P p) := by
  intro h
  obtain ⟨f,hf⟩ := eff
  obtain ⟨c,sim⟩ := HOM.Computability.MachineSimulation.simulate d
  apply no_pcp_program (.seq f c)
  intro p
  obtain ⟨out,run,a⟩ := h p
  exact ⟨out.scan == yes d.extraSymbols,.seq (hf p) (sim _ out run),
    beq_iff_eq.trans (a.trans (ok p).symm)⟩

theorem no_reject {w : Input → Bits} {P : Input → Prop}
    (eff : Effective inputCode bitsCode w) (ok : ∀ p, Solution p ↔ P p)
    (c : Algorithm) :
    ¬ ∀ p, (∃ y, Eval c (bitsCode (w p)) y) ↔ ¬ P p := by
  intro h
  obtain ⟨f,hf⟩ := HOM.Computability.eff_comp effective_cards eff
  let g : Algorithm := .seq f c
  have k : P (selfCards g.write) ↔ ∃ v, Eval g g.write v :=
    (ok _).symm.trans (self_iff g)
  have no : ¬ P (selfCards g.write) := by
    intro yes
    obtain ⟨v,hv⟩ := k.mp yes
    change Eval (.seq f c) g.write v at hv
    cases hv with
    | seq a b =>
      cases Eval.unique a (hf g.write)
      exact (h _).mp ⟨v,b⟩ yes
  obtain ⟨v,b⟩ := (h _).mpr no
  exact no (k.mpr ⟨v,.seq (hf g.write) b⟩)

theorem identity_undecidable (d : Program) : ¬ ∀ r, PureIdentity r → Scan.Answers d r :=
  fun h => no_machine Print.identity_bits reduction d (fun p => h _ (pure_identity p))

theorem unary_undecidable (d : Program) : ¬ ∀ r, UnaryTarget r → Scan.Answers d r :=
  fun h => no_machine Print.unary_bits unary_reduction d (fun p => h _ (unary_target p))

theorem binary_undecidable (d : Program) : ¬ ∀ r, BinaryTarget r → Scan.Answers d r :=
  fun h => no_machine Print.binary_bits binary_reduction d (fun p => h _ (binary_target p))

theorem two_undecidable (d : Program) :
    ¬ ∀ r, TwoTargets r → DecidesAt d r.bits r.Solvable :=
  fun h => no_machine Print.two_bits two_reduction d (fun p => h _ (two_targets p))

theorem pure_undecidable (d : Program) :
    ¬ ∀ r, PureIdentity r → DecidesAt d (Scan.bits r) (PureSolution r) :=
  fun h => no_machine Print.identity_bits pure_reduction d (fun p => h _ (pure_identity p))

theorem identity_negative (c : Algorithm) :
    ¬ ∀ r, PureIdentity r → ((∃ y, Eval c (bitsCode (Scan.bits r)) y) ↔ ¬ Solvable r) :=
  fun h => no_reject Print.identity_bits reduction c (fun p => h _ (pure_identity p))

theorem unary_negative (c : Algorithm) :
    ¬ ∀ r, UnaryTarget r → ((∃ y, Eval c (bitsCode (Scan.bits r)) y) ↔ ¬ Solvable r) :=
  fun h => no_reject Print.unary_bits unary_reduction c (fun p => h _ (unary_target p))

theorem binary_negative (c : Algorithm) :
    ¬ ∀ r, BinaryTarget r → ((∃ y, Eval c (bitsCode (Scan.bits r)) y) ↔ ¬ Solvable r) :=
  fun h => no_reject Print.binary_bits binary_reduction c (fun p => h _ (binary_target p))

theorem two_negative (c : Algorithm) :
    ¬ ∀ r, TwoTargets r → ((∃ y, Eval c (bitsCode r.bits) y) ↔ ¬ r.Solvable) :=
  fun h => no_reject Print.two_bits two_reduction c (fun p => h _ (two_targets p))

def Language (K : Problem → Prop) (bs : Bits) :=
  ∃ r, Scan.read bs = some r ∧ K r ∧ Solvable r

theorem language_undecidable (K : Problem → Prop) (d : Program)
    (h : ¬ ∀ r, K r → Scan.Answers d r) : ¬ DecidesLanguage d (Language K) := by
  intro v
  apply h
  intro r k
  obtain ⟨out,run,ans⟩ := v (Scan.bits r)
  exact ⟨out,run,ans.trans (by simp [Language,Scan.read_bits,k])⟩

theorem identity_language (d : Program) : ¬ DecidesLanguage d (Language PureIdentity) :=
  language_undecidable _ d (identity_undecidable d)

theorem unary_language (d : Program) : ¬ DecidesLanguage d (Language UnaryTarget) :=
  language_undecidable _ d (unary_undecidable d)

theorem binary_language (d : Program) : ¬ DecidesLanguage d (Language BinaryTarget) :=
  language_undecidable _ d (binary_undecidable d)

theorem two_language (d : Program) : ¬ DecidesLanguage d GroundPair.Language := by
  intro h
  apply two_undecidable d
  intro r k
  obtain ⟨out,run,ans⟩ := h r.bits
  exact ⟨out,run,ans.trans (GroundPair.language_bits r k)⟩

end Matching.Fixed
