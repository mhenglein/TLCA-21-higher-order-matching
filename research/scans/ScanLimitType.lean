import ScanLimitOps
import ScanLimitSeed
import ScanLimitMap

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
open OneWorld (Point Move)
variable {A B X C : Type} {i : X → Data} {a b d : Ty} {k : Nat}

def Tab.atTy (c : Tab C) : (a : Ty) → Tab (V C a)
  | .atom _ => c
  | .arr a b => (c.atTy a).fn (c.atTy b)

def tyTag (c : Data) : Ty → Data
  | .atom _ => c
  | .arr a b => maps (tyTag c a) (tyTag c b)

theorem ty_tag (c : Tab C) (a : Ty) : tyTag c.tag a = (c.atTy a).tag := by
  induction a with
  | atom => rfl
  | arr _ _ l r => rw [tyTag,l,r,maps_tag]; rfl

theorem eff_typeTag (a : Ty) {f : X → Data} (h : Effective i id f) :
    Effective i id (fun x => tyTag (f x) a) := by
  induction a with
  | atom => exact h
  | arr _ _ l r => exact maps_eff l r

theorem get_fn (a : Tab A) (b : Tab B) (f : A → B) (x : A) :
    get ((a.fn b).enc f) (a.enc x) = b.enc (f x) := read_graph a _ _

theorem get_app (c : Tab C) (f : V C (a ⇒ b)) (x : V C a) :
    get ((c.atTy (a ⇒ b)).enc f) ((c.atTy a).enc x) = (c.atTy b).enc (f x) :=
  get_fn _ _ _ _

theorem build_fn (a : Tab A) (b : Tab B) (u : Data → Data) (v : A → B)
    (h : ∀ x, u (a.enc x) = b.enc (v x)) : build a.tag u = (a.fn b).enc v := by
  rw [build_tag,show (fun x => u (a.enc x)) = (fun x => b.enc (v x)) from funext h]
  rfl

end Matching.Scan.Limit
