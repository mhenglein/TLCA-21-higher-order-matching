import ScanSyntax

namespace Matching.Scan

open HOM.BinarySyntax (Shape)
open HOM.Computability.Printing (emit Bits)
variable {Γ Δ : Ctx} {a b : Ty}

def readTy : Shape → Ty
  | .leaf i => .atom i
  | .node u v => readTy u ⇒ readTy v

theorem read_ty (a : Ty) : readTy (ty a) = a := by
  induction a with
  | atom => rfl
  | arr _ _ l r => rw [ty,readTy,l,r]

def readCtx : Shape → Ctx
  | .leaf _ => []
  | .node a g => readTy a :: readCtx g

theorem read_context (g : Ctx) : readCtx (context g) = g := by
  induction g with
  | nil => rfl
  | cons _ _ ih => rw [context,readCtx,read_ty,ih]

abbrev Typed (Γ : Ctx) := Σ a, Tm Γ a

def lookup : (Γ : Ctx) → Nat → Option (Σ a, Var Γ a)
  | [],_ => none
  | a :: _,0 => some ⟨a,.vz⟩
  | _ :: g,n+1 => (lookup g n).map (fun x => ⟨x.1,.vs x.2⟩)

theorem read_ix (x : Var Γ a) : lookup Γ (ix x) = some ⟨a,x⟩ := by
  induction x with
  | vz => rfl
  | vs _ ih => rw [ix,lookup,ih]; rfl

def decode (Γ : Ctx) : Shape → Option (Typed Γ)
  | .leaf 1 => some ⟨O,.con 0⟩
  | .leaf 2 => some ⟨D,.con 1⟩
  | .leaf 5 => some ⟨P,.con 2⟩
  | .node (.leaf 0) (.leaf j) =>
      (lookup Γ j).map (fun z => ⟨z.1,.var z.2⟩)
  | .node (.leaf 3) (.node f x) => do
      let ⟨a ⇒ b,u⟩ ← decode Γ f | none
      let ⟨c,v⟩ ← decode Γ x
      if h : c = a then return ⟨b,.app u (cast (congrArg (Tm Γ) h) v)⟩ else none
  | .node (.leaf 4) (.node a body) =>
      (decode (readTy a :: Γ) body).map (fun x => ⟨readTy a ⇒ x.1,.lam x.2⟩)
  | .node (.leaf 6) (.node a (.leaf i)) => some ⟨readTy a,.con i⟩
  | _ => none

theorem read_symbol (Γ : Ctx) (a : Ty) (i : Nat) :
    decode Γ (symbol a i) = some ⟨a,.con i⟩ := by
  unfold symbol
  split
  · next h => obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; rfl
  split
  · next h => obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; rfl
  split
  · next h => obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; rfl
  rw [decode,read_ty]

theorem read_term (t : Tm Γ a) : decode Γ (term t) = some ⟨a,t⟩ := by
  induction t with
  | var i => rw [term,decode,read_ix]; rfl
  | con i => exact read_symbol _ _ _
  | app _ _ l r => simp [term,decode,l,r]
  | lam _ ih => rw [term,decode,read_ty,ih]; rfl

end Matching.Scan
