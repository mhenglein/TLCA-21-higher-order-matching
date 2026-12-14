import FixedPairBits

/-! Effective printers for the actual encoded problems. -/
namespace Matching.Fixed.Print

open Scan (GT GV GTm O D P mono term ix ty)
open HOM.Surface (erase index feed)
open HOM.BinarySyntax (Shape termShape typeShape)
open HOM.Computability
open HOM.Computability.Printing (Bits emit emit_node node application bitsCode)
open HOM.PCP (Input reduce)
open HOM.Computability.Alphabet (inputCode)
open TypedSpines (arrows)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty} {g ts : List GT} {a b : GT} {L : Type}
open HOM.Computability.Printing (tyPrefix eff_app eff_node eff_foldr pull base_pull eff_type)
open HOM.Computability.Alphabet (Mark marks view eff_marks)
variable {E : Type} {e : E → Data} {i : L → Data} {labels : E → List L}

theorem unknown : Effective inputCode bitsCode (fun p => emit (ty (U p))) := by
  have dom := eff_type eff_marks
  have old : Effective inputCode bitsCode
      (fun p => emit (ty (mono (arrows (reduce p).parameters)))) := by
    apply eff_congr dom
    intro p
    rw [Scan.mono_code,Scan.eq_type]
  apply eff_congr (eff_node (eff_const _ _ (emit (ty D))) (eff_node (eff_const _ _ (emit (ty O))) old))
  intro p
  simp only [ty,emit_node]

theorem packed {t : ∀ p : Input, Tm [U p] S} (r : Tm [] S)
    (l : Effective inputCode bitsCode (fun p => emit (term (t p)))) :
    Effective inputCode bitsCode (fun p => Scan.bits ⟨[U p],S,t p,r⟩) := by
  have ctx := eff_node unknown (eff_const _ _ (emit (.leaf 0)))
  have bodies := eff_node l (eff_const _ _ (emit (term r)))
  apply eff_congr (eff_node ctx (eff_node (eff_const _ _ (emit (ty S))) bodies))
  intro p
  simp only [Scan.bits,Scan.shape,Scan.context,emit_node]

theorem identity_bits : Effective inputCode bitsCode (fun p => Scan.bits (fixed p)) :=
  packed (t := Q) identity print_product

theorem unary_bits : Effective inputCode bitsCode (fun p => Scan.bits (unary p)) := by
  apply packed (t := fun p => single (Q p)) succ
  apply eff_congr (eff_app (eff_const _ _ (emit (term (probe (Γ := []))))) print_product)
  intro p
  exact (put_app probe (Q p)).symm

theorem put_first (q : Tm Γ C) :
    emit (term (first q)) =
      application (application (emit (term q)) (emit (term (skip (Γ := [])))))
        (emit (term (base (Γ := [])))) := by
  erw [first,put_app,put_app q skip]
  rfl

theorem put_second (q : Tm Γ C) (s : Tm Γ D) :
    emit (term (second q s)) =
      application (application (emit (term q)) (emit (term (skip (Γ := [])))))
        (application (application (emit (term q)) (emit (term s))) (emit (term (base (Γ := []))))) := by
  erw [second,put_app,put_app q skip,put_app,put_app q s]
  rfl

theorem first_bits : Effective inputCode bitsCode (fun p => emit (term (first (Q p)))) := by
  have outer := eff_app print_product (eff_const _ _ (emit (term (skip (Γ := [])))))
  apply eff_congr (eff_app outer (eff_const _ _ (emit (term (base (Γ := []))))))
  intro p
  exact (put_first _).symm

theorem second_bits (s : ∀ {Γ : Ctx}, Tm Γ D)
    (h : ∀ Γ, term (s (Γ := Γ)) = term (s (Γ := []))) :
    Effective inputCode bitsCode (fun p => emit (term (second (Q p) s))) := by
  have outer := eff_app print_product (eff_const _ _ (emit (term (skip (Γ := [])))))
  have inner := eff_app print_product (eff_const _ _ (emit (term (s (Γ := [])))))
  apply eff_congr (eff_app outer (eff_app inner (eff_const _ _ (emit (term (base (Γ := [])))))))
  intro p
  rw [put_second,h [U p]]

theorem binary_bits : Effective inputCode bitsCode (fun p => Scan.bits (binary p)) := by
  apply packed (t := fun p => Scan.pair (first (Q p)) (second (Q p) branch))
    (Scan.pair base (.app branch base))
  apply eff_congr (Scan.side_eff first_bits (second_bits (@branch) (fun _ => rfl)))
  intro p
  exact (Scan.paired _ _).symm

theorem two_bits : Effective inputCode bitsCode (fun p => (two p).bits) := by
  have l := eff_node first_bits (eff_const _ _ (emit (term (base (Γ := [])))))
  have r := eff_node (second_bits (@succ) (fun _ => rfl))
    (eff_const _ _ (emit (term (.app succ base : Tm [] O))))
  apply eff_congr (eff_node unknown (eff_node l r))
  intro p
  simp only [GroundPair.bits,GroundPair.shape,two,emit_node]

end Matching.Fixed.Print
