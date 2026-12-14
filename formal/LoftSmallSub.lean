import LoftSlots

namespace Matching.Loft.SmallOps

open Visit (size Small Prefix)

variable {Γ Δ : Ctx} {a b : Ty} {i m n : Nat} {A : Sig}

/-- Substitution at a head can preserve a neutral prefix, erase the entire
spine, or consume one operand at no more than its own cost. -/
inductive Outcome (A : Sig) (n : Nat) : {a : Ty} → Tm Γ a → Prop
  | neutral {a : Ty} {t : Tm Γ a} : Prefix A n t → Outcome A n t
  | erase {a : Ty} {t : Tm Γ a} : Conv t (spare Γ a) → 0 < n → Outcome A n t
  | action {a : Ty} {i : Nat} {f : Tm Γ (a ⇒ .atom i)} :
      (∀ x : Tm Γ a, Long x → Uses A x → Small A (size x) (.app f x)) → Outcome A n f

theorem Outcome.base {t : Tm Γ (.atom i)} (h : Outcome A m t) : Small A m t := by
  cases h with
  | neutral z => exact z.base
  | erase p k => exact ⟨.con 0,p,.base (.con 0),Or.inr ⟨i,rfl,rfl⟩,k⟩

theorem Outcome.app {f : Tm Γ (a ⇒ b)} {x : Tm Γ a}
    (h : Outcome A m f) (w : Small A n x) : Outcome A (m+n) (.app f x) := by
  cases h with
  | neutral z => exact .neutral (z.app w)
  | erase c p =>
    exact .erase ((Conv.app c (.refl x)).trans (app_spare _))
      (Nat.lt_of_lt_of_le p (Nat.le_add_right _ _))
  | action z =>
    obtain ⟨u,q,l,g,k⟩ := w
    obtain ⟨v,r,j,h,p⟩ := z u l g
    cases j with
    | base e =>
      exact .neutral ⟨v,(Conv.app (.refl _) q).trans r,e,h,
        Nat.le_trans p (Nat.le_trans k (Nat.le_add_left _ _))⟩

def Supply (A : Sig) (σ : Sub Γ Δ) :=
  ∀ {a} (j : Var Γ a) {Ω : Ctx} (ρ : Ren Δ Ω), Outcome A 1 (ren ρ (σ j))

theorem Supply.under {σ : Sub Γ Δ} (w : Supply A σ) (b : Ty) :
    Supply A (slift (b := b) σ) := by
  intro a x Ω ρ
  cases x with
  | vz => exact .neutral ⟨.var (ρ .vz),.refl _,.var _,trivial,Nat.le_refl _⟩
  | vs j =>
    change Outcome A 1 (ren ρ (ren shift (σ j)))
    rw [ren_ren]
    exact w j _

theorem supply (t : Tm Γ a) (g : Uses A t) (σ : Sub Γ Δ) (w : Supply A σ) :
    (Long t → Small A (size t) (sub σ t)) ∧
    (Head t → Outcome A (size t) (sub σ t)) := by
  induction t generalizing Δ with
  | var j =>
    have z := w j (fun x => x)
    rw [ren_id] at z
    exact ⟨fun l => by cases l; exact z.base,fun _ => z⟩
  | @con Γ a i =>
    have z : Outcome A 1 (.con i : Tm Δ a) := .neutral ⟨_,.refl _,.con _,g,Nat.le_refl _⟩
    exact ⟨fun l => by cases l; exact z.base,fun _ => z⟩
  | lam t ih =>
    refine ⟨?_,by intro l; cases l⟩
    intro l
    cases l with
    | lam p => exact ((ih g _ (w.under _)).1 p).lam
  | app f x l r =>
    have base (u : Head (.app f x)) : Outcome A (size (.app f x)) (sub σ (.app f x)) := by
      cases u with
      | app hf hx => exact ((l g.1 σ w).2 hf).app ((r g.2 σ w).1 hx)
    exact ⟨fun p => by cases p with | base h => exact (base h).base,base⟩

theorem apply_input {f : Tm Γ (a ⇒ b)} {x : Tm Γ a} (l : Long f) (g : Uses A f)
    (u : ∀ {Ω : Ctx} (ρ : Ren Γ Ω), Outcome A 1 (ren ρ x)) :
    Small A (size f) (.app f x) := by
  cases l with
  | lam p =>
    rename_i t
    have w : Supply A (single x) := by
      intro _ j Ω ρ
      cases j with
      | vz => exact u ρ
      | vs y => exact .neutral ⟨.var (ρ y),.refl _,.var _,trivial,Nat.le_refl _⟩
    obtain ⟨v,e,l,h,k⟩ := (supply t g _ w).1 p
    exact ⟨v,(Conv.beta t x).trans e,l,h,k⟩

end Matching.Loft.SmallOps
