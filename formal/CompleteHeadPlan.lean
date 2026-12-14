import CompleteHeadNormalize
import Visibility

namespace Matching.CompleteHead
open Visibility

abbrev Slot (a : Ty) := Option (Tm [] a)
abbrev Labels (Γ : Ctx) := ∀ {a}, Var Γ a → Slot a

def Plan : Ty → Type
  | .atom _ => Unit
  | a ⇒ b => Slot a × Plan b

abbrev Plans (Γ : Ctx) := ∀ {a}, Var Γ a → Plan a

variable {Γ : Ctx} {a b : Ty} {K : Sig} {r : Labels Γ}

def emptyRates : Rates [] := fun x => nomatch x
def noLabels : Labels [] := fun x => nomatch x
def vac : Ren [] Γ := fun x => nomatch x

def add (r : Labels Γ) (s : Slot a) : Labels (a :: Γ)
  | _, .vz => s
  | _, .vs x => r x

def marked (s : Slot a) := s.isSome.toNat

def Suitable (K : Sig) (s : Slot a) :=
  ∀ t, s = some t → Clean K true t

def Prepared (K : Sig) (r : Labels Γ) :=
  ∀ {b} (x : Var Γ b), Suitable K (r x)

def Valid (K : Sig) : (a : Ty) → Plan a → Prop
  | .atom _, _ => True
  | _ ⇒ b, p => Suitable K p.1 ∧ Valid K b p.2

theorem prepared_add {s : Slot a} (h : Prepared K r) (g : Suitable K s) :
    Prepared K (add r s) := by
  intro _ i
  cases i with
  | vz => exact g
  | vs i => exact h i

def rate : Slot a → Rate a
  | none => zero a
  | some t => toll 1 a (charge emptyRates t)

def pay : (a : Ty) → Plan a → Rate a → Nat
  | .atom _, _, x => x
  | _ ⇒ b, p, f => pay b p.2 (f (rate p.1))

theorem empty_stable : Related emptyRates emptyRates := by intro _ x; cases x

theorem rate_stable (s : Slot a) : Cmp 0 a (rate s) (rate s) := by
  cases s with
  | none => exact cmp_zero _
  | some t =>
    exact cmp_toll (l := 0) (cmp_charge empty_stable t) (Nat.le_refl 1)

theorem pay_mono (p : Plan a) : Prices a (pay a p) := by
  induction a with
  | atom => exact fun h => h
  | arr a b _ ih =>
    intro k x y h
    rw [Cmp] at h
    exact ih p.2 (h _ _ (rate_stable p.1))

def Supports (r : Labels Γ) (e d : Rates Γ) :=
  Related e d ∧ ∀ {b} (i : Var Γ b) (t : Tm [] b), r i = some t →
    Cmp 1 b (charge emptyRates t) (d i)

theorem supports_add {e d : Rates Γ} (h : Supports r e d) (s : Slot a) :
    Supports (add r s) (extend (rate s) e) (extend (rate s) d) := by
  refine ⟨related_more h.1 (rate_stable s),?_⟩
  intro _ i t eq
  cases i with
  | vz =>
    change s = some t at eq
    subst s
    exact cmp_pay (cmp_charge empty_stable _) (Nat.le_refl _)
  | vs i => exact h.2 i t eq

theorem supports_local {e d : Rates Γ} (h : Supports r e d) {u v : Rate a}
    (g : Cmp 0 a u v) : Supports (add r none) (extend u e) (extend v d) := by
  refine ⟨related_more h.1 g,?_⟩
  intro _ i t eq
  cases i with
  | vz => cases eq
  | vs i => exact h.2 i t eq

end Matching.CompleteHead
