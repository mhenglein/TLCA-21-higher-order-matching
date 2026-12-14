import ScanParse

namespace Matching.Scan

open HOM.BinarySyntax (Shape)
open HOM.Computability.Printing (emit Bits)
variable {Γ Δ : Ctx} {a b : Ty}

def typed (Γ : Ctx) (a : Ty) (s : Shape) : Option (Tm Γ a) := do
  let z ← decode Γ s
  if h : z.1 = a then some (cast (congrArg (Tm Γ) h) z.2) else none

theorem typed_term (t : Tm Γ a) : typed Γ a (term t) = some t := by
  simp [typed,read_term]

def unpack (Γ : Ctx) (a : Ty) (l r : Shape) : Option Problem := do
  return ⟨Γ,a,← typed Γ a l,← typed [] a r⟩

def parse : Shape → Option Problem
  | .node g (.node t (.node l r)) => unpack (readCtx g) (readTy t) l r
  | _ => none

theorem parse_shape (q : Problem) : parse (shape q) = some q := by
  rw [shape,parse,read_context,read_ty]
  simp [unpack,typed_term]

def read (bs : Bits) : Option Problem := do
  let words := BinaryCards.parse 0 bs
  let (s,[]) ← HOM.BinarySyntax.parse words.length words | none
  let q ← parse s
  if bits q = bs then some q else none

theorem read_bits (q : Problem) : read (bits q) = some q := by
  have e : BinaryCards.parse 0 (bits q) = HOM.BinarySyntax.stream (shape q) :=
    (BinaryCards.parse_encode id _).trans (List.map_id _)
  have h := HOM.BinarySyntax.parse_stream (shape q) [] _ (HOM.BinarySyntax.enough (shape q))
  rw [List.append_nil] at h
  simp [read,e,h,parse_shape]

theorem faithful {p q : Problem} (h : bits p = bits q) : p = q :=
  Option.some.inj ((read_bits p).symm.trans ((congrArg read h).trans (read_bits q)))

def Language (bs : Bits) := ∃ q, read bs = some q ∧ Solvable q

theorem language_bits (q : Problem) : Language (bits q) ↔ Solvable q := by
  simp [Language,read_bits]

end Matching.Scan
