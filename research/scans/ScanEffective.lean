import ScanPrintRows

namespace Matching.Scan

open HOM.BinarySyntax (Shape)
open HOM.Computability
open HOM.Computability.Printing
open HOM.PCP (Input reduce)
open HOM.Computability.Alphabet (inputCode)
variable {ts : List GT} {Γ : Ctx}

variable {E B : Type} {i : E → Data} {a : B → Data}

theorem tail_eff (a : B → Data) :
    Effective (Data.list a) (Data.list a) List.tail := by
  refine ⟨.right,?_⟩
  intro xs
  cases xs <;> exact .right

theorem side_eff {f g : E → Bits} (l : Effective i bitsCode f) (r : Effective i bitsCode g) :
    Effective i bitsCode (fun x => side (f x) (g x)) :=
  eff_app (eff_app (eff_const _ _ _) l) r

theorem gather_eff : Effective (Data.list bitsCode) bitsCode gather := by
  have last := eff_snd unitCode (pairCode bitsCode bitsCode)
  exact eff_foldr (op := fun _ => side) unitCode bitsCode bitsCode
    (side_eff (eff_second last) (eff_first last)) (eff_id _) (eff_const _ _ _) (eff_const _ _ ())

theorem expand_eff : Effective bitsCode bitsCode expand :=
  eff_append (eff_const _ _ (side [] [])) (tail_eff Data.bit)

theorem left_eff : Effective inputCode bitsCode (fun p => gather ((lines p).map expand)) :=
  eff_comp (eff_map' expand_eff eff_lines) gather_eff

theorem right_eff : Effective inputCode bitsCode
    (fun p => gather ((false :: (lines p).tail.map (fun _ => true)).map mirror)) := by
  have tail := eff_comp eff_lines (tail_eff bitsCode)
  have copies := eff_map' (eff_const bitsCode bitsCode (mirror true)) tail
  have words := eff_cons (eff_const _ bitsCode (mirror false)) copies
  apply eff_congr (eff_comp words gather_eff)
  intro x
  simp [List.map_map,Function.comp_def]

theorem effective : Effective inputCode bitsCode (fun p => bits (instanceOf p)) := by
  have labels := eff_type Alphabet.eff_marks
  have ctx := eff_node labels (eff_const _ _ (emit (.leaf 0)))
  have body := eff_node (eff_const _ _ (emit (.leaf 0))) (eff_node left_eff right_eff)
  exact eff_congr (eff_node ctx body) fun p => (write_single p).symm

end Matching.Scan
