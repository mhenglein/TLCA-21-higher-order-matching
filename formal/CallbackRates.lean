import CallbackSumRate

namespace Matching.Callback

open CompleteHead (Rate Rates Related Cmp charge zero cmp_zero cmp_charge cmp_pay)

inductive Label (Γ : Ctx) : Ty → Type
  | low {a : Ty} (small : a.order ≤ 3) : Label Γ a
  | rigid (a : Ty) : Label Γ a
  | bank {i m : Nat} (g : Panel Γ i (m+1)) : Label Γ (H i (m+1))

abbrev Labels (Γ : Ctx) := ∀ {a}, Var Γ a → Label Γ a

def Label.shifted : {a : Ty} → Label Γ a → Label (b :: Γ) a
  | _, .low p => .low p
  | _, .rigid a => .rigid a
  | _, .bank g => .bank (fun s => .vs (g s))

def stackL (B : Labels Γ) (l : Label (a :: Γ) a) : Labels (a :: Γ)
  | _, .vz => l
  | _, .vs x => (B x).shifted

def Charge (e : Rates Γ) : {a : Ty} → Label Γ a → Rate a → Prop
  | _, .bank g, v => ∀ j, Cmp 1 _ (charge e (program g j)) v
  | _, .low _, _ | _, .rigid _, _ => True

def Funded (B : Labels Γ) (e d : Rates Γ) :=
  Related e d ∧ ∀ {a} (x : Var Γ a), Charge e (B x) (d x)

variable {Γ : Ctx} {a b : Ty} {B : Labels Γ} {e d : Rates Γ} {u v : Rate a}
  {z : Rate b} {l : Label (a :: Γ) a} {s : Label Γ b} {i m : Nat}

theorem cost_shift (e : Rates Γ) (u : Rate a) (g : Panel Γ i m) (j : Fin m) :
    charge (extend u e) (program (fun t => .vs (g t)) j) = charge e (program g j) := by
  exact (congrArg (charge (extend u e)) (program_ren shift g j).symm).trans
    (CompleteHead.charge_ren _ _ _)

theorem charge_weak (p : Charge e s z) (u : Rate a) :
    Charge (extend u e) s.shifted z := by
  cases s with
  | low | rigid => trivial
  | bank g =>
    intro j
    rw [cost_shift]
    exact p j

theorem Funded.enter (h : Funded B e d) (w : Cmp 0 a u v) (p : Charge (extend u e) l v) :
    Funded (stackL B l) (extend u e) (extend v d) := by
  refine ⟨CompleteHead.related_more h.1 w,?_⟩
  intro _ x
  cases x with
  | vz => exact p
  | vs i => exact charge_weak (h.2 i) u

theorem Funded.localAt (h : Funded B e d) (w : Cmp 0 a u v) :
    Funded (stackL B (.rigid a)) (extend u e) (extend v d) :=
  h.enter w trivial

theorem Funded.addHigh (h : Funded B e e) (g : Panel Γ i (m+1)) :
    Funded (stackL B (.bank (fun s => .vs (g s))))
      (extend (high e g) e) (extend (high e g) e) := by
  apply h.enter (high_valid h.1 g)
  intro j
  rw [cost_shift]
  exact high_strict h.1 g j

end Matching.Callback
