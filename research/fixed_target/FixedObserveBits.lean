import FixedObserveHard

/-! The input consists of a type and two closed pure terms, encoded
as an ordinary equation with an empty unknown context. Here the
question is agreement in all pure contexts for a fixed observation. -/
namespace Matching.Fixed.Observation

open Scan (N O D P)
open HOM.PCP (Input Solution)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty}
open Scan (One)
open Adversary.Powers (numeral)
open Adversary.Powers (power Counts dark up observe recognize eval_numeral)
open HOM.Computability (Data Effective eff_id eff_not eff_const eff_congr)
open HOM.Computability.Printing (Bits bitsCode emit application node emit_node eff_node eff_app)
open HOM.Computability.Alphabet (inputCode)
open Scan (ty term)
open MachineDiagonal (Program Finishes initial yes)

def bits (f g : Tm [] S) := Scan.bits ⟨[],S,f,g⟩

theorem query_bits (n : Nat) (b : Bool) :
    Effective inputCode bitsCode (fun p => emit (term (termAt n b p))) := by
  have k := eff_app (eff_const _ _ (emit (term (amplify n b)))) Print.print_product
  apply eff_congr (Print.eff_bind Print.unknown k)
  intro p
  rw [termAt,query,Print.put_lam,Print.put_app,Scan.shift_code]

theorem pair_bits (n : Nat) :
    Effective inputCode bitsCode (fun p => bits (termAt n false p) (termAt n true p)) := by
  have t := eff_node Print.unknown (eff_const _ _ (emit (ty C)))
  have fg := eff_node (query_bits n false) (query_bits n true)
  apply eff_congr (eff_node (eff_const _ _ (emit (.leaf 0))) (eff_node t fg))
  intro p
  simp only [bits,Scan.bits,Scan.shape,Scan.context,ty,emit_node]

theorem no_complement {w : Input → Bits} {P : Input → Prop}
    (eff : Effective inputCode bitsCode w) (ok : ∀ p, Solution p ↔ ¬ P p)
    (d : Program) : ¬ ∀ p, DecidesAt d (w p) (P p) := by
  intro h
  obtain ⟨f,hf⟩ := eff
  obtain ⟨c,sim⟩ := HOM.Computability.MachineSimulation.simulate d
  obtain ⟨flip,neg⟩ := eff_not (eff_id Data.bit)
  apply HOM.Computability.Diagonal.no_pcp_program (.seq f (.seq c flip))
  intro p
  obtain ⟨out,run,a⟩ := h p
  refine ⟨!(out.scan == yes d.extraSymbols),.seq (hf p) (.seq (sim _ out run) (neg _)),?_⟩
  simp [ok,a]

theorem undetectable (n : Nat) (u : 0 < n) (d : Program) :
    ¬ ∀ (S : Ty) (f g : Tm [] S), S.order = 6 → Uses [] f → Uses [] g →
      DecidesAt d (bits f g) (Detects n f g) :=
  fun h => no_machine (pair_bits n) (detects n u) d
    (fun p => h _ _ _ (sixth p) (typed _ _ _) (typed _ _ _))

theorem undecidable (n : Nat) (u : 0 < n) (d : Program) :
    ¬ ∀ (S : Ty) (f g : Tm [] S), S.order = 6 → Uses [] f → Uses [] g →
      DecidesAt d (bits f g) (EqAt n f g) :=
  fun h => no_complement (pair_bits n) (observation n u) d
    (fun p => h _ _ _ (sixth p) (typed _ _ _) (typed _ _ _))

theorem not_recognizable (n : Nat) (u : 0 < n) (c : Algorithm) :
    ¬ ∀ (S : Ty) (f g : Tm [] S), S.order = 6 → Uses [] f → Uses [] g →
      ((∃ y, HOM.Computability.Eval c (bitsCode (bits f g)) y) ↔ EqAt n f g) := by
  intro h
  apply no_reject (pair_bits n) (observation n u) c
  intro p
  rw [Classical.not_not]
  exact h _ _ _ (sixth p) (typed _ _ _) (typed _ _ _)

end Matching.Fixed.Observation
