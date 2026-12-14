import FixedRender

/-! Encode a factor from its row, then concatenate the factors
as an actual Church product. The machine reads the original PCP
table and builds a single matching instance. -/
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

def insert : Bits :=
  application (application (emit (termShape (.var 2))) (emit (termShape (.var 1))))
    (emit (termShape (.var 0)))

def makeRow (dom t : Bits) : Bits :=
  bindBits (emit (ty D)) (bindBits (emit (ty O)) (application (bindBits dom t) insert))

def requireOne (b : Bool) (w : Bits) : Bits :=
  if b then w else application (emit (term (inc (Γ := [])))) w

def encodeFactor (r : HOM.Row ts) := emit (term (factor r))

def rowCode (ls : List L) (q : HOM.Query L) : Bits :=
  requireOne q.target (makeRow (tyPrefix ls) (spine ls q))

theorem put_row (t : GTm [a] .o) :
    emit (term (row t)) = makeRow (emit (typeShape a)) (quoteArg t) := by
  unfold row makeRow
  erw [put_lam,put_lam,put_app,put_lam,Scan.mono_code,put_body,put_app,put_app]
  rfl

theorem put_calibrate (b : Bool) (t : Tm Γ C) :
    emit (term (calibrate b t)) = requireOne b (emit (term t)) := by
  cases b
  · exact put_app inc t
  · rfl

theorem put_factor (ls : List L) (q : HOM.Query L) :
    encodeFactor (q.row ls) = rowCode ls q := by
  rw [encodeFactor,factor,put_calibrate,put_row,put_spine]
  exact congrArg (fun w => requireOne q.target (makeRow w (spine ls q)))
    (HOM.Computability.Printing.type_eq ls)

theorem put_system (ls : List L) (n : ls ≠ []) (as : List (HOM.Atom L)) :
    (HOM.system ls n as).equations.map encodeFactor =
      (HOM.Base.rows L ++ as.map HOM.Atom.compile).map (rowCode ls) := by
  change ((HOM.Base.rows L ++ as.map HOM.Atom.compile).map (fun q => q.row ls)).map encodeFactor = _
  rw [List.map_map]
  exact List.map_congr_left (fun q _ => put_factor ls q)

theorem code_pull {K : Type} (f : K → L) (q : HOM.Query L) (ls : List K) :
    rowCode ls (pull f q) = rowCode (ls.map f) q := by
  simp [rowCode,spine,pull,tyPrefix,List.foldl_map,List.foldr_map]

def lines (p : Input) : List Bits :=
  (HOM.Base.rows Mark ++ (PCPPrinter.atoms p).map HOM.Atom.compile).map (rowCode (marks p))

theorem put_lines (p : Input) : (reduce p).equations.map encodeFactor = lines p := by
  unfold lines
  refine (put_system (HOM.PCP.alphabet p) (by simp [HOM.PCP.alphabet])
    (HOM.PCP.constraints p)).trans ?_
  rw [← PCPPrinter.atoms_eq p,base_pull (@Alphabet.view p),← Alphabet.marks_eq p]
  simp only [List.map_append,List.map_map,Function.comp_def,PCPPrinter.compile_pull,code_pull]

def multiply (l r : Bits) : Bits :=
  application (application (emit (term (Adversary.Powers.mult (Γ := [])))) l) r

def combine (ws : List Bits) := ws.foldr multiply (emit (term (one (Γ := []))))

theorem put_product (rs : List (HOM.Row ts)) :
    emit (term (product rs)) = combine (rs.map encodeFactor) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [product,Adversary.Powers.join,put_app,put_app,ih]
    rfl

theorem put_Q (p : Input) : emit (term (Q p)) = combine (lines p) := by
  rw [Q,put_product,put_lines]

end Matching.Fixed.Print
