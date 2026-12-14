import FixedTemplates

/-! A program for the exact syntax of the multiplication term, using
Tsukada's PCPPrinter predicates, edge enumeration and finite templates. -/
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
open HOM.Computability.Alphabet (markCode isSrc isStart isEnd onTrack atPos sourceIs mismatch)
open HOM.Computability.PCPPrinter (leading between edges checkSymbol edgeCode)

def line (p : Input) (a : HOM.Atom Mark) := rowCode (marks p) a.compile

theorem enable {f : Mark → Bool} (h : Effective markCode Data.bit f) :
    Enabled inputCode markCode (fun _ => f) :=
  eff_comp (eff_snd inputCode markCode) h

theorem front : Effective inputCode (Data.list bitsCode) (fun p => leading.map (line p)) := by
  have src := enable PCPPrinter.src_eff
  have init := enable PCPPrinter.start_eff
  have either := enable (eff_or PCPPrinter.src_eff PCPPrinter.start_eff)
  exact eff_cons (eff_first_row eff_marks src)
    (eff_cons (eff_next_row eff_marks false src either)
      (eff_cons (eff_next_row eff_marks true (enable PCPPrinter.end_eff) init) (eff_const _ _ [])))

theorem middle : Effective inputCode (Data.list bitsCode)
    (fun p => ((edges p).map between).map (line p)) := by
  let input := pairCode inputCode edgeCode
  have idx := eff_second (eff_fst input markCode)
  have mark := eff_snd input markCode
  have startPos : Enabled input markCode (fun x => atPos x.2.1 x.2.2) :=
    PCPPrinter.at_eff mark (eff_first idx) (eff_second idx)
  have toPos : Enabled input markCode (fun x => atPos x.2.1 (x.2.2+1)) :=
    PCPPrinter.at_eff mark (eff_first idx) (eff_succ (eff_second idx))
  have each := eff_next_row (eff_comp (eff_fst inputCode edgeCode) eff_marks) false startPos toPos
  apply eff_congr (eff_map (op := fun p k => line p (between k)) inputCode edgeCode bitsCode
    each PCPPrinter.eff_edges (eff_id inputCode))
  intro p
  rw [List.map_map]
  rfl

theorem orders : Effective inputCode (Data.list bitsCode)
    (fun p => PCPPrinter.fixed.map (line p)) := by
  have src := enable PCPPrinter.src_eff
  have up := enable (PCPPrinter.track_eff true)
  have down := enable (PCPPrinter.track_eff false)
  exact eff_cons (eff_order_row eff_marks up)
    (eff_cons (eff_order_row eff_marks down)
    (eff_cons (eff_gap_row eff_marks false src src up)
    (eff_cons (eff_gap_row eff_marks false src src down) (eff_const _ _ []))))

theorem letters : Effective inputCode (Data.list bitsCode)
    (fun p => ([HOM.PCP.Symbol.bit false,.bit true,.sep].map checkSymbol).map (line p)) := by
  simp only [List.map_map]
  apply Templates.static_list
  intro s _
  exact eff_gap_row eff_marks true (enable PCPPrinter.src_eff) (enable (PCPPrinter.sourceIs_eff s))
    (enable (PCPPrinter.mismatch_eff s))

theorem print_lines : Effective inputCode (Data.list bitsCode) lines := by
  have qs := eff_append (eff_append (eff_append front middle) orders) letters
  apply eff_congr (eff_append (eff_base eff_marks) qs)
  intro p
  simp [lines,line,PCPPrinter.atoms,List.map_map,Function.comp_def]
  rfl

theorem print_product : Effective inputCode bitsCode (fun p => emit (term (Q p))) := by
  have data := eff_snd unitCode (pairCode bitsCode bitsCode)
  have step := eff_app (eff_app
    (eff_const _ _ (emit (term (Adversary.Powers.mult (Γ := []))))) (eff_second data))
    (eff_first data)
  have program := eff_foldr (op := fun _ => multiply) unitCode bitsCode bitsCode step print_lines
    (eff_const _ _ (emit (term (one (Γ := []))))) (eff_const _ _ ())
  exact eff_congr program fun p => (put_Q p).symm

end Matching.Fixed.Print
