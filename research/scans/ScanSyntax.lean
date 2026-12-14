import ScanPost
import Computability.Printing

namespace Matching.Scan

open HOM.BinarySyntax (Shape)
open HOM.Computability.Printing (emit Bits)
variable {Γ Δ : Ctx} {a b : Ty}

/-- Full syntax, including atom identifiers and the types of rigid
constants. Special short tags for a, c and the binary constructor. -/
def ty : Ty → Shape
  | .atom i => .leaf i
  | a ⇒ b => .node (ty a) (ty b)

def context : Ctx → Shape
  | [] => .leaf 0
  | a :: g => .node (ty a) (context g)

def ix : {Γ : Ctx} → {a : Ty} → Var Γ a → Nat
  | _, _, .vz => 0
  | _, _, .vs i => ix i + 1

def symbol (a : Ty) (i : Nat) : Shape :=
  if (a,i) = (O,0) then .leaf 1
  else if (a,i) = (D,1) then .leaf 2
  else if (a,i) = (P,2) then .leaf 5
  else .node (.leaf 6) (.node (ty a) (.leaf i))

def term : {Γ : Ctx} → {a : Ty} → Tm Γ a → Shape
  | _, _, .var x => .node (.leaf 0) (.leaf (ix x))
  | _, a, .con i => symbol a i
  | _, _, .app t u => .node (.leaf 3) (.node (term t) (term u))
  | _, _, @Tm.lam a _ _ t => .node (.leaf 4) (.node (ty a) (term t))

def shape (q : Problem) : Shape :=
  .node (context q.unknowns) (.node (ty q.result) (.node (term q.lhs) (term q.rhs)))

def bits (q : Problem) := emit (shape q)

theorem mono_code (a : GT) : ty (mono a) = HOM.BinarySyntax.typeShape a := by
  induction a with
  | o => rfl
  | arr a b h k => rw [mono,ty,h,k,HOM.BinarySyntax.typeShape]

theorem ix_name {g : List GT} {a : GT} (x : GV g a) : ix (name x) = HOM.Surface.index x := by
  induction x with
  | z => rfl
  | s i ih => exact congrArg Nat.succ ih

theorem put_code {g : List GT} {a : GT} (t : GTm g a) :
    term (put t) = HOM.BinarySyntax.termShape (HOM.Surface.erase t) := by
  induction t with
  | var x => rw [put,term,ix_name]; rfl
  | a | c => rfl
  | app f s l r =>
    change Shape.node (.leaf 3) (.node (term (put f)) (term (put s))) = _
    rw [l,r]; rfl
  | @lam a _ _ t ih =>
    change Shape.node (.leaf 4) (.node (ty (mono a)) (term (put t))) = _
    rw [mono_code,ih]; rfl

theorem ren_code (t : Tm Γ a) (ρ : Ren Γ Δ) (e : ∀ {b} (x : Var Γ b), ix (ρ x) = ix x) :
    term (ren ρ t) = term t := by
  induction t generalizing Δ with
  | var x => rw [ren,term,term,e]
  | con => rfl
  | app _ _ l r => rw [ren,term,l _ e,r _ e,term]
  | lam _ ih =>
    rw [ren,term,term,ih]
    intro b x
    cases x with
    | vz => rfl
    | vs i => exact congrArg Nat.succ (e i)

theorem shift_code (t : Tm [] a) : term (sub (empty (Δ := Γ)) t) = term t := by
  let ρ : Ren [] Γ := fun x => nomatch x
  have p := ren_code t ρ (fun x => nomatch x)
  rw [← sub_id (ren ρ t),sub_ren,empty_unique (fun i => vars (ρ i)) empty] at p
  exact p

end Matching.Scan
