import StretchCover

namespace Matching.StretchOps

open Callback
open TraceCut (Trial)
open Positive (Preserves)

variable {Γ Δ : Ctx} {a b : Ty} {F : Frame} {p : Trial Γ} {B : Labels Γ}
  {t u : Tm Γ a} {f g : Tm Γ (a ⇒ b)} {s r : Tm (a :: Γ) b}

theorem Keep.self (F : Frame) (B : Labels Γ) (t : Tm Γ a) : Keep F B t t :=
  fun _ _ => Positive.identity _ _

theorem Keep.app (h : Keep F B f g) (l : Keep F B t u) :
    Keep F B (.app f t) (.app g u) :=
  fun p v => h p v _ weak_id _ _ (l p v)

def stepTrial (p : Trial Γ) (ρ : Ren p.ctx Δ) (x : Tm Δ a) : Trial (a :: Γ) :=
  ⟨push x (shiftTrial p ρ).give⟩

theorem enter_trial (p : Trial Γ) (ρ : Ren p.ctx Δ) (h : Weak ρ) (x : Tm Δ a)
    (v : Inputs B 0 (onTrial p)) :
    Inputs (under B a) 0 (onTrial (stepTrial p ρ x)) := by
  have eq : @onTrial _ (stepTrial p ρ x) =
      @extendBy _ a (value false (names false) x) (onTrial (shiftTrial p ρ)) := by
    funext _ j; cases j <;> rfl
  rw [eq,shifted _ _ h]
  exact v.push (trusted_names _ _ _) (twins _ false) (by unfold bound; split <;> trivial)

theorem beta (F : Frame) (p : Trial Γ) (ρ : Ren p.ctx Δ) (h : Weak ρ) (x : Tm Δ a)
    (s : Tm (a :: Γ) b) :
    F.denote (sub p.give (.lam s)) (F.denote x) = F.denote (sub (stepTrial p ρ x).give s) := by
  rw [← Positive.kept F (sub p.give (.lam s)) ρ h]
  have e := Conv.beta (ren (rlift ρ) (sub (slift p.give) s)) x
  rw [under_lam] at e
  exact e.semantic F.interp F.env

theorem Keep.lam (h : Keep F (under B a) s r) :
    Keep F B (.lam s) (.lam r) := by
  intro p v Δ ρ q x y z
  have k : Preserves F b Δ (F.denote (sub p.give (.lam s)) (F.denote x))
      (F.denote (sub p.give (.lam r)) (F.denote x)) := by
    rw [beta F p ρ q,beta F p ρ q]
    exact h _ (enter_trial _ _ q x v)
  exact Positive.transitive k (Positive.identity F (sub p.give (.lam r)) ρ q x y z)

theorem Keep.test {i : Nat} {t u : Tm Γ (O i)}
    (h : Keep F B t u) (v : Inputs B 0 (onTrial p)) (s : Succeeds F t p) :
    Conv (sub p.give t) (sub p.give u) := by
  obtain ⟨c,l⟩ := s
  have k : F.observe (sub p.give u) = some c := h p v _ weak_id _ l
  exact conv_iff.mpr (((F.accurate_nf _).1 c l).symm.trans ((F.accurate_nf _).1 c k))

end Matching.StretchOps
