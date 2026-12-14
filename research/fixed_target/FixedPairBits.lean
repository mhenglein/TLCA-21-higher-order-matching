import FixedPrinter

/-! Encode a pair as one type and two ordinary pairs of terms.
No object-language constructors are introduced by this encoding. -/
namespace Matching.Fixed.GroundPair

open Scan (O term typed ty readTy)
open HOM.BinarySyntax (Shape)
open HOM.Computability.Printing (emit Bits)

def shape (q : GroundPair) : Shape :=
  .node (Scan.ty q.ty) (.node (.node (term q.left₀) (term q.right₀))
                         (.node (term q.left₁) (term q.right₁)))

def bits (q : GroundPair) := emit q.shape

def parse : Shape → Option GroundPair
  | .node s (.node (.node x a) (.node y b)) => do
      let t := readTy s
      return ⟨t,← typed [t] O x,← typed [t] O y,← typed [] O a,← typed [] O b⟩
  | _ => none

theorem parse_shape (q : GroundPair) : parse q.shape = some q := by
  rw [shape,parse,Scan.read_ty]
  simp [Scan.typed_term]

def read (bs : Bits) : Option GroundPair := do
  let words := BinaryCards.parse 0 bs
  let (s,[]) ← HOM.BinarySyntax.parse words.length words | none
  let q ← parse s
  if q.bits = bs then some q else none

theorem read_bits (q : GroundPair) : read q.bits = some q := by
  have e : BinaryCards.parse 0 q.bits = HOM.BinarySyntax.stream q.shape :=
    (BinaryCards.parse_encode id _).trans (List.map_id _)
  have h := HOM.BinarySyntax.parse_stream q.shape [] _ (HOM.BinarySyntax.enough q.shape)
  rw [List.append_nil] at h
  simp [read,e,h,parse_shape]

theorem faithful {p q : GroundPair} (h : p.bits = q.bits) : p = q :=
  Option.some.inj ((read_bits p).symm.trans ((congrArg read h).trans (read_bits q)))

def Language (bs : Bits) := ∃ q, read bs = some q ∧ TwoTargets q ∧ q.Solvable

theorem language_bits (q : GroundPair) (h : TwoTargets q) : Language q.bits ↔ q.Solvable := by
  simp [Language,read_bits,h]

end Matching.Fixed.GroundPair
