import StretchSegments

namespace Matching.StretchOps

open Callback
open CompleteHead (Cmp Rates charge Clean Related)

abbrev Plan (Γ : Ctx) := ∀ {a}, Var Γ a → Option (Tm Γ a)

def extendPlan (R : Plan Γ) (v : Option (Tm Γ a)) : Plan (a :: Γ)
  | _, .vz => v.map (ren shift)
  | _, .vs x => (R x).map (ren shift)

def nextPlan (R : Plan Γ) (a : Ty) : Plan (a :: Γ) := extendPlan R (none : Option (Tm Γ a))

def Prepared (A : Sig) (R : Plan Γ) :=
  ∀ {a} (x : Var Γ a) (t : Tm Γ a), R x = some t → Clean A false t

def Priced (R : Plan Γ) (r s : Rates Γ) :=
  Related r s ∧ ∀ {a} (x : Var Γ a) (t : Tm Γ a), R x = some t → Cmp 1 a (charge r t) (s x)

def hard (B : Labels Γ) (R : Plan Γ) : {a : Ty} → Tm Γ a → Bool
  | _, .var j => cut (B j) && (R j).isNone
  | _, .con _ => true
  | _, .lam _ => false
  | _, .app f _ => hard B R f

variable {Γ : Ctx} {a : Ty} {R : Plan Γ} {r s : Rates Γ} {A : Sig}
  {v : Option (Tm Γ a)} {x y : CompleteHead.Rate a}

theorem Prepared.enter (h : Prepared A R) (p : ∀ t, v = some t → Clean A false t) :
    Prepared A (extendPlan R v) := by
  intro _ j u g
  cases j with
  | vz =>
    obtain ⟨t,e,rfl⟩ := Option.map_eq_some_iff.mp g
    exact CompleteHead.clean_ren (p t e) _
  | vs j =>
    obtain ⟨t,e,rfl⟩ := Option.map_eq_some_iff.mp g
    exact CompleteHead.clean_ren (h j _ e) _

theorem Prepared.more (h : Prepared A R) (a : Ty) : Prepared A (nextPlan R a) :=
  h.enter (by intro _ g; cases g)

theorem Priced.enter (h : Priced R r s) (w : Cmp 0 a x y)
    (p : ∀ t, v = some t → Cmp 1 a (charge r t) y) :
    Priced (extendPlan R v) (extend x r) (extend y s) := by
  refine ⟨CompleteHead.related_more h.1 w,?_⟩
  intro _ j u g
  cases j with
  | vz =>
    obtain ⟨t,e,rfl⟩ := Option.map_eq_some_iff.mp g
    rw [CompleteHead.charge_ren]
    exact p t e
  | vs j =>
    obtain ⟨t,e,rfl⟩ := Option.map_eq_some_iff.mp g
    rw [CompleteHead.charge_ren]
    exact h.2 j _ e

theorem Priced.more (h : Priced R r s) (w : Cmp 0 a x y) :
    Priced (nextPlan R a) (extend x r) (extend y s) :=
  h.enter w (by intro _ g; cases g)

end Matching.StretchOps
