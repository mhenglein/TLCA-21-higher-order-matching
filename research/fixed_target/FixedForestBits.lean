import FixedHard

/-! Encode the type of the shared unknown once, followed by a list
of ordinary pairs of term codes. Decode constructor targets explicitly. -/
namespace Matching.Fixed.Forest

open Scan (O D P One)
open Adversary.Trim (C one)
open HOM.PCP (Input Solution)
variable {Γ Δ : Ctx} {S T : Ty}
open Scan (ty term)
open HOM.BinarySyntax (Shape)
open HOM.Computability (Effective eff_const eff_congr)
open HOM.Computability.Printing (Bits bitsCode emit node emit_node eff_node eff_app)
open HOM.Computability.Alphabet (inputCode)
open MachineDiagonal (Program)

def readGoal : Shape → Option Goal
  | .leaf 1 => some .a
  | .node (.leaf 3) (.node (.leaf 2) v) => return .c (← readGoal v)
  | .node (.leaf 3) (.node (.node (.leaf 3) (.node (.leaf 5) x)) y) =>
      return .p (← readGoal x) (← readGoal y)
  | _ => none

theorem read_ground (t : Goal) : readGoal (term (ground t)) = some t := by
  induction t with
  | a => rfl
  | c x ih =>
    change readGoal (.node (.leaf 3) (.node (.leaf 2) (term (ground x)))) = _
    rw [readGoal,ih]
    rfl
  | p x y l r =>
    change readGoal (.node (.leaf 3) (.node (.node (.leaf 3) (.node (.leaf 5)
      (term (ground x)))) (term (ground y)))) = _
    rw [readGoal,l,r]
    rfl

def rowsShape : List (Row S) → Shape
  | [] => .leaf 0
  | r :: rs => .node (.node (term r.1) (term (ground r.2))) (rowsShape rs)

def rowsRead (s : Ty) : Shape → Option (List (Row s))
  | .leaf 0 => some []
  | .node (.node x y) rs => do
      return (← Scan.typed [s] O x, ← readGoal y) :: (← rowsRead s rs)
  | _ => none

theorem read_rows (rs : List (Row S)) : rowsRead S (rowsShape rs) = some rs := by
  induction rs with
  | nil => rfl
  | cons r _ ih => simp [rowsShape,rowsRead,Scan.typed_term,read_ground,ih]

def shape (u : Suite) : Shape := .node (ty u.arg) (rowsShape u.rows)
def bits (u : Suite) := emit (shape u)

def parse : Shape → Option Suite
  | .node t rs => return ⟨Scan.readTy t,← rowsRead (Scan.readTy t) rs⟩
  | _ => none

theorem parse_shape (u : Suite) : parse (shape u) = some u := by
  rw [shape,parse,Scan.read_ty,read_rows]
  rfl

def read (bs : Bits) : Option Suite := do
  let words := BinaryCards.parse 0 bs
  let (s,[]) ← HOM.BinarySyntax.parse words.length words | none
  let u ← parse s
  if bits u = bs then some u else none

theorem read_bits (u : Suite) : read (bits u) = some u := by
  have e : BinaryCards.parse 0 (bits u) = HOM.BinarySyntax.stream (shape u) :=
    (BinaryCards.parse_encode id _).trans (List.map_id _)
  have h := HOM.BinarySyntax.parse_stream (shape u) [] _ (HOM.BinarySyntax.enough (shape u))
  rw [List.append_nil] at h
  simp [read,e,h,parse_shape]

theorem faithful {u v : Suite} (h : bits u = bits v) : u = v :=
  Option.some.inj ((read_bits u).symm.trans ((congrArg read h).trans (read_bits v)))

end Matching.Fixed.Forest
