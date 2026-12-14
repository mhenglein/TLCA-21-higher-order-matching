import FixedSeventh

/-! Machine-level undecidability with exactly two closed arguments
and two fixed targets. -/
namespace Matching.Fixed

open Scan (N O D P)
open HOM.PCP (Input Solution)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty}
open Scan (One)
open Adversary.Powers (numeral)
open HOM.Computability (Effective)
open HOM.Computability.Printing (Bits bitsCode emit application node emit_node eff_node eff_app)
open HOM.Computability.Alphabet (inputCode)
open Scan (ty term)
open MachineDiagonal (Program)
open HOM.Computability (eff_const)
open Print (eff_bind put_lam unknown first_bits second_bits)

theorem put_call (f : Tm [] (Ask S)) : emit (term (call f)) =
    application (emit (HOM.BinarySyntax.termShape (.var 0))) (emit (term f)) := by
  rw [call,Print.put_app,Scan.shift_code]
  rfl

theorem judge_bits : Effective inputCode bitsCode (fun p => emit (ty (Judge (U p)))) := by
  have o := eff_const inputCode bitsCode (emit (ty O))
  apply HOM.Computability.eff_congr (eff_node (eff_node unknown o) o)
  intro p
  simp only [ty,emit_node]

theorem print_call {f : ∀ p : Input, Tm [U p] O}
    (k : Effective inputCode bitsCode (fun p => emit (term (f p)))) :
    Effective inputCode bitsCode (fun p => emit (term (call (.lam (f p))))) := by
  apply HOM.Computability.eff_congr (eff_app
    (eff_const _ _ (emit (HOM.BinarySyntax.termShape (.var 0)))) (eff_bind unknown k))
  intro p
  rw [put_call,put_lam]

theorem interpolation_bits :
    Effective inputCode bitsCode (fun p => (interpolation p).bits) := by
  have f := print_call (f := fun p => first (Q p)) first_bits
  have g := print_call (f := fun p => second (Q p) succ) (second_bits (@succ) (fun _ => rfl))
  have l := eff_node f (eff_const _ _ (emit (term (base (Γ := [])))))
  have r := eff_node g (eff_const _ _ (emit (term (.app succ base : Tm [] O))))
  apply HOM.Computability.eff_congr (eff_node judge_bits (eff_node l r))
  intro p
  simp only [GroundPair.bits,GroundPair.shape,interpolation,interpolate,emit_node,low,high]

theorem interpolation_undecidable (d : Program) :
    ¬ ∀ r, Seventh r → DecidesAt d r.bits r.Solvable :=
  fun h => no_machine interpolation_bits interpolation_reduction d (fun p => h _ (seventh p))

theorem pure_interpolation_undecidable (d : Program) :
    ¬ ∀ r, Seventh r → DecidesAt d r.bits r.Pure := by
  have k (p : Input) : Solution p ↔ (interpolation p).Pure :=
    ⟨interpolation_pure p,fun ⟨σ,v,_⟩ => (interpolation_reduction p).mpr ⟨σ,v⟩⟩
  exact fun h => no_machine interpolation_bits k d (fun p => h _ (seventh p))

theorem interpolation_negative (c : Algorithm) :
    ¬ ∀ r, Seventh r → ((∃ y, HOM.Computability.Eval c (bitsCode r.bits) y) ↔ ¬ r.Solvable) :=
  fun h => no_reject interpolation_bits interpolation_reduction c (fun p => h _ (seventh p))

end Matching.Fixed
