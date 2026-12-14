import ScanPost
import ScanLimitTable
import LimitTest
import NormalForms

namespace Matching.Scan.Limit

open HOM.PCP (Input reduce)
open OneWorld (Point Move)
variable {C : Type} {k : Nat} {Γ : Ctx} {a : Ty}

abbrev Flat (C : Type) (_ : Nat) := C
abbrev V (C : Type) := Val (Flat C)

structure Seed (C : Type) (k : Nat) where
  act : Move k → Bool
  base : (Point k → C) → Bool

def OK (s : Seed C k) :=
  s.act id = true ∧
  (∀ r u, s.act r = true → s.act u = true → s.act (fun j => r (u j)) = true) ∧
  ∀ r, s.act r = true → ∀ x, s.base x = true → s.base (fun j => x (r j)) = true

def Holds (s : Seed C k) : (a : Ty) → (Point k → V C a) → Prop
  | .atom _, x => s.base x = true
  | .arr a b, f => ∀ r, s.act r = true → ∀ x, Holds s a x → Holds s b (fun j => f (r j) (x j))

abbrev Kind (m : HOM.Matching) := mono (TypedSpines.arrows m.parameters)

def noneEnv (C : Type) : Assignment (Flat C) [] := fun i => nomatch i

def InModel (m : HOM.Matching) (s : Seed C k) (c : Constants (Flat C)) :=
  ∃ v : V C (Kind m), Holds s (Kind m) (fun _ => v) ∧
    ∀ r ∈ m.equations, eval c (extend v (noneEnv C)) (item r).input =
      eval c (noneEnv C) (item r).goal

def Full (m : HOM.Matching) :=
  ∀ (C : Type) (_ : Nonempty (Tab C)) (k : Nat) (s : Seed C k) (c : Constants (Flat C)),
    OK s → InModel m s c

end Matching.Scan.Limit
