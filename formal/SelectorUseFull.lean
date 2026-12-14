import SelectorUseMore

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

variable {Γ Δ : Ctx} {a : Ty} {e : Env Γ Δ}

/-- Substitution into ground slots is additive. The other names
must stay neutral, even under a lambda in a supplied program. -/
theorem scale (t : Tm Γ a) (p : Static e) :
    (Long t → Pays Long (size t) (fun m => sub (e m) t)) ∧
    (Head t → Lead (size t) (fun m => sub (e m) t)) := by
  induction t generalizing Δ with
  | var x =>
    exact ⟨fun l => by cases l; exact p x,fun _ => p x⟩
  | @con Γ a j =>
    have h := (Pays.fixed (t := (.con j : Tm Δ a)) (Head.con _)).lead
    exact ⟨fun l => by cases l; exact h,fun _ => h⟩
  | lam u ih =>
    constructor
    · intro l
      cases l with
      | lam l => exact ((ih (p.lift _)).1 l).lam
    · intro l; cases l
  | app f u l r =>
    have h (w : Head (.app f u)) :
        Pays Head (size (.app f u)) (fun m => sub (e m) (.app f u)) := by
      obtain ⟨g,k⟩ := Visit.parts (q := false) w
      exact Pays.app ((l p).2 g) ((r p).1 k)
    exact ⟨fun v => h (by cases v; assumption) |>.safe.read,fun v => (h v).lead⟩

theorem low {a : Ty} (h : a.order ≤ 1) : ∃ i, a = .atom i := by
  cases a with
  | atom => exact ⟨_,rfl⟩
  | arr a b =>
    have g := Nat.max_le.mp h
    have d : 1 ≤ a.order := by
      cases a with
      | atom => exact Nat.le_refl _
      | arr => exact Nat.le_trans (Nat.succ_pos _) (Nat.le_max_left _ _)
    omega

end Matching.SelectorUse
