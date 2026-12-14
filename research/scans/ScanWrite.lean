import ScanBits
import Computability.PCPPrinter
import PaperInstance

namespace Matching.Scan

open HOM.BinarySyntax (Shape)
open HOM.Computability
open HOM.Computability.Printing
open HOM.PCP (Input reduce)
open HOM.Computability.Alphabet (inputCode)
variable {ts : List GT} {Γ : Ctx}

def side (x y : Bits) := application (application (emit (.leaf 5)) x) y

theorem paired (x y : Tm Γ O) : emit (term (pair x y)) = side (emit (term x)) (emit (term y)) := by
  change emit (.node (.leaf 3) (.node (.node (.leaf 3)
    (.node (.leaf 5) (term x))) (term y))) = _
  simp only [emit_node,side,application]

/-- The row code already has one node followed by two term codes.
Remove its node and prepend the two applications and their head. -/
def expand (w : Bits) := side [] [] ++ w.tail

theorem expand_node (x y : Bits) : expand (node x y) = side x y := by
  simp [expand,side,application,node,List.append_assoc]

def rowBits (r : HOM.Row ts) : Bits :=
  node (quoted (HOM.Surface.left r)) (quoted (HOM.Surface.right r))

def gather (ws : List Bits) := ws.foldr side (emit (.leaf 1))

def mirror (b : Bool) : Bits :=
  let w := quoted (GroundConversion.numeral (g := []) b.toNat)
  side w w

theorem encode_in (r : HOM.Row ts) : emit (term (item r).input) = quoted (HOM.Surface.left r) :=
  congrArg emit (put_code _)

theorem encode_out (r : HOM.Row ts) : emit (term (item r).goal) = quoted (HOM.Surface.right r) :=
  congrArg emit (put_code _)

theorem write_left (rs : List (HOM.Row ts)) :
    emit (term (left (rs.map item))) = gather ((rs.map rowBits).map expand) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,left,paired,ih,paired,shift_code]
    simp only [encode_in,encode_out,List.map_cons,rowBits,expand_node,gather,List.foldr_cons]

theorem write_right (rs : List (HOM.Row ts)) :
    emit (term (right (rs.map item))) = gather ((rs.map HOM.Row.target).map mirror) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,right,paired,ih,paired]
    simp only [encode_out,List.map_cons,mirror,gather,List.foldr_cons,HOM.Surface.right]

def combine (typeBits l r : Bits) : Bits :=
  node (node typeBits (emit (.leaf 0))) (node (emit (.leaf 0)) (node l r))

theorem rendering (m : HOM.Matching) :
    bits (compile m) = combine (emit (HOM.BinarySyntax.typeShape (TypedSpines.arrows m.parameters)))
      (gather ((m.equations.map rowBits).map expand))
      (gather ((m.equations.map HOM.Row.target).map mirror)) := by
  unfold bits shape compile join
  simp only [context,mono_code,emit_node,write_left,write_right,combine]
  rfl

end Matching.Scan
