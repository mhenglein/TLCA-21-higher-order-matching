import ScanLimitPrintRows

/- Adapted from Takeshi Tsukada, hom-lean, Computability/PCPPrinter.lean,
https://github.com/agent-tsukada/hom-lean, CC BY 4.0
https://creativecommons.org/licenses/by/4.0/
Carry a parameter across every row and return the interpreted arguments. -/

namespace Matching.Scan.Limit

open HOM.Computability HOM.Computability.Alphabet
open HOM.PCP (Input Symbol)

namespace Printer

open HOM.Computability.PCPPrinter
variable {E : Type} {i : E → Data} {v : E → Render}

def instanceRow (v : E → Render) (x : Input × E) (a : HOM.Atom Mark) :=
  line (v x.2) (marks x.1) a.compile

theorem initial (h : CanPrint i v) :
    Effective (pairCode inputCode i) (Data.list rowCode)
      (fun x => leading.map (instanceRow v x)) := by
  have labels := eff_comp (eff_fst inputCode i) eff_marks
  have printer : CanPrint (pairCode inputCode i) (fun x => v x.2) := h.move (eff_snd inputCode i)
  have mark := eff_snd (pairCode inputCode i) markCode
  have s := eff_comp mark src_eff
  have a := eff_comp mark start_eff
  have b := eff_comp mark end_eff
  exact eff_cons (first printer labels s)
    (eff_cons (nextRow printer labels false s (eff_or s a))
    (eff_cons (nextRow printer labels true b a) (eff_const _ _ [])))

theorem internal (h : CanPrint i v) :
    Effective (pairCode inputCode i) (Data.list rowCode)
      (fun x => ((edges x.1).map between).map (instanceRow v x)) := by
  let d := pairCode inputCode i
  let e := pairCode d edgeCode
  have labels := eff_comp (eff_first (eff_fst d edgeCode)) eff_marks
  have printer : CanPrint e (fun x => v x.1.2) := h.move (eff_second (eff_fst d edgeCode))
  have mark := eff_snd e markCode
  have edge := eff_second (eff_fst e markCode)
  have t := eff_first edge
  have j := eff_second edge
  have each := nextRow (src := fun x => atPos x.2.1 x.2.2)
    (dst := fun x => atPos x.2.1 (x.2.2+1)) printer labels false
    (at_eff mark t j) (at_eff mark t (eff_succ j))
  exact eff_congr (eff_map (op := fun x k => instanceRow v x (between k)) d edgeCode rowCode
    each (eff_comp (eff_fst inputCode i) eff_edges) (eff_id d))
    (fun _ => by simp [List.map_map,Function.comp_def])

theorem finalRows (h : CanPrint i v) :
    Effective (pairCode inputCode i) (Data.list rowCode)
      (fun x => (fixed ++ [Symbol.bit false,.bit true,.sep].map checkSymbol).map (instanceRow v x)) := by
  have labels := eff_comp (eff_fst inputCode i) eff_marks
  have printer : CanPrint (pairCode inputCode i) (fun x => v x.2) := h.move (eff_snd inputCode i)
  have mark := eff_snd (pairCode inputCode i) markCode
  have s := eff_comp mark src_eff
  have l := eff_comp mark (track_eff true)
  have r := eff_comp mark (track_eff false)
  simp only [List.map_append,List.map_map]
  apply eff_append (eff_cons (orderRow printer labels l) (eff_cons (orderRow printer labels r)
    (eff_cons (gap printer labels false s s l) (eff_cons (gap printer labels false s s r)
      (eff_const _ _ [])))))
  apply Templates.static_list
  intro b _
  exact gap printer labels true s (eff_comp mark (sourceIs_eff b)) (eff_comp mark (mismatch_eff b))

end Printer

theorem render_eff {E : Type} (i : E → Data) (v : E → Render)
    (h : ∀ {a : GT} (t : GTm [] a), Effective i id (fun e => v e t)) :
    Effective (pairCode Alphabet.inputCode i) (Data.list (pairCode (Data.list id) Data.bit))
      (fun x => render (v x.2) (HOM.PCP.reduce x.1)) := by
  have base := Printer.base (Printer.CanPrint.move h (eff_snd inputCode i))
    (eff_comp (eff_fst inputCode i) eff_marks)
  have rows := eff_append (eff_append (Printer.initial h) (Printer.internal h)) (Printer.finalRows h)
  apply eff_congr (eff_append base rows)
  intro x
  simp [Printer.rows,PCPPrinter.atoms,Printer.instanceRow,List.map_map,Function.comp_def]
  rfl

end Matching.Scan.Limit
