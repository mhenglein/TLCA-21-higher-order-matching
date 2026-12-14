import ScanWrite

namespace Matching.Scan

open HOM.BinarySyntax (Shape)
open HOM.Computability
open HOM.Computability.Printing
open HOM.PCP (Input reduce)
open HOM.Computability.Alphabet (inputCode)
variable {ts : List GT} {Γ : Ctx}

open HOM.Computability.Alphabet (Mark marks view marks_eq eff_marks)
open HOM.Computability.PCPPrinter (render)

def lines (p : Input) : List Bits :=
  (HOM.Base.rows Mark ++ (PCPPrinter.atoms p).map HOM.Atom.compile).map (row (marks p))

theorem row_eqn {L : Type} (ls : List L) (q : HOM.Query L) :
    rowBits (q.row ls) = row ls q := by
  have v := row_eq ls q
  rw [emit_node] at v
  exact v

theorem system_lines {L : Type} (ls : List L) (n : ls ≠ []) (as : List (HOM.Atom L)) :
    ((HOM.system ls n as).equations.map rowBits) =
      (HOM.Base.rows L ++ as.map HOM.Atom.compile).map (row ls) := by
  change ((HOM.Base.rows L ++ as.map HOM.Atom.compile).map (fun q => q.row ls)).map rowBits = _
  rw [List.map_map]
  exact List.map_congr_left fun q _ => row_eqn ls q

theorem eq_lines (p : Input) : (reduce p).equations.map rowBits = lines p := by
  unfold reduce lines
  erw [system_lines]
  rw [← PCPPrinter.atoms_eq p,base_pull (@view p),← marks_eq p]
  simp only [List.map_append,List.map_map,Function.comp_def,PCPPrinter.compile_pull,row_pull]

theorem eq_number (p : Input) :
    (reduce p).equations.map HOM.Row.target = false :: (lines p).tail.map (fun _ => true) := by
  rw [← eq_lines p,HOM.PCP.reduction_targets,List.map_const']
  have k := congrArg List.length (HOM.PCP.reduction_targets p)
  rw [List.length_tail,List.length_map]
  simp only [List.length_map,List.length_cons,List.length_replicate] at k
  rw [k,Nat.add_sub_cancel]

theorem eq_type (p : Input) :
    emit (HOM.BinarySyntax.typeShape (TypedSpines.arrows (reduce p).parameters)) =
      tyPrefix (marks p) := by
  rw [← marks_eq p]
  change emit (HOM.BinarySyntax.typeShape (HOM.unknown (HOM.PCP.alphabet p))) = _
  rw [type_eq]
  simp [tyPrefix,List.foldr_map]

theorem eff_lines : Effective inputCode (Data.list bitsCode) lines := by
  have extra := eff_append (eff_append (eff_append PCPPrinter.eff_leading PCPPrinter.eff_between)
    PCPPrinter.eff_fixed) PCPPrinter.eff_symbols
  have all := eff_append (Templates.base eff_marks) extra
  apply eff_congr all
  intro p
  simp [lines,PCPPrinter.atoms,render,List.map_map,Function.comp_def]
  rfl

theorem write_single (p : Input) :
    bits (instanceOf p) = combine (tyPrefix (marks p))
      (gather ((lines p).map expand))
      (gather ((false :: (lines p).tail.map (fun _ => true)).map mirror)) := by
  rw [instanceOf,rendering,eq_number,eq_lines,eq_type]

end Matching.Scan
