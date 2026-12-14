import ProfileCode

/-! Substituting unary identities for variables in a long term does
not increase its expense. An identity in head position contracts
directly onto an argument of ground type. -/
namespace Matching.Profile

open Ground Star

variable {Γ Δ : Ctx} {a b : Ty} {K : Sig} {m n : Nat}

def Small (K : Sig) (n : Nat) (t : Tm Γ a) :=
  ∃ u, Conv t u ∧ Long u ∧ Uses K u ∧ expense u ≤ n

def Prefix (K : Sig) (n : Nat) (t : Tm Γ a) :=
  ∃ u, Conv t u ∧ Head u ∧ Uses K u ∧ expense u ≤ n

theorem Small.weaken {t : Tm Γ a} (h : Small K m t) (e : m ≤ n) : Small K n t := by
  obtain ⟨u,q,l,g,p⟩ := h
  exact ⟨u,q,l,g,Nat.le_trans p e⟩

theorem Small.lam {t : Tm (a :: Γ) b} (h : Small K m t) :
    Small K (m + charge a) (.lam t) := by
  obtain ⟨u,q,l,g,p⟩ := h
  exact ⟨_,.lam q,.lam l,g,Nat.add_le_add_right p _⟩

theorem Prefix.base {i : Nat} {t : Tm Γ (.atom i)} (h : Prefix K m t) :
    Small K m t := by
  obtain ⟨u,q,l,g,p⟩ := h
  exact ⟨u,q,.base l,g,p⟩

theorem Prefix.app {f : Tm Γ (a ⇒ b)} {t : Tm Γ a}
    (h : Prefix K m f) (p : Small K n t) :
    Prefix K (max m n) (.app f t) := by
  obtain ⟨u,r,l,g,w⟩ := h
  obtain ⟨v,s,k,j,d⟩ := p
  exact ⟨_,.app r s,.app l k,⟨g,j⟩,Nat.max_le.mpr ⟨Nat.le_trans w (Nat.le_max_left _ _),Nat.le_trans d (Nat.le_max_right _ _)⟩⟩

inductive Idle : {a : Ty} → Tm Γ a → Prop
  | identity (i : Nat) : Idle (.lam (.var .vz) : Tm Γ (U i))

def Simple (ρ : Sub Γ Δ) := ∀ {a} (x : Var Γ a), (∃ y, ρ x = .var y) ∨ Idle (ρ x)

theorem simple_under {ρ : Sub Γ Δ} (w : Simple ρ) (b : Ty) : Simple (slift (b := b) ρ) := by
  intro a x
  cases x with
  | vz => exact .inl ⟨_,rfl⟩
  | vs y =>
    change (∃ u, ren shift (ρ y) = (.var u : Tm (b :: Δ) _)) ∨ Idle (ren (shift (a := b)) (ρ y))
    rcases w y with ⟨u,e⟩ | v
    · dsimp only at e
      rw [e]; exact .inl ⟨_,rfl⟩
    · right
      dsimp only at v
      generalize ρ y = z at v ⊢
      cases v
      exact .identity _

theorem simple_term (t : Tm Γ a) (g : Uses K t) (ρ : Sub Γ Δ) (w : Simple ρ) :
    (Long t → Small K (expense t) (sub ρ t)) ∧
    (Head t → Prefix K (expense t) (sub ρ t) ∨ Idle (sub ρ t)) := by
  induction t generalizing Δ with
  | var j =>
    rw [sub]
    rcases w j with ⟨y,e⟩ | p
    · dsimp only at e
      rw [e]
      have z : Prefix K 0 (.var y) := ⟨_,.refl _,.var _,trivial,Nat.zero_le _⟩
      exact ⟨fun l => by cases l; exact z.base,fun _ => .inl z⟩
    · refine ⟨?_,fun _ => .inr p⟩
      intro l
      cases l
      dsimp only at p
      generalize ρ j = z at p
      cases p
  | @con Γ a i =>
    have z : Prefix K 0 (.con i : Tm Δ a) := ⟨_,.refl _,.con _,g,Nat.zero_le _⟩
    exact ⟨fun l => by cases l; exact z.base,fun _ => .inl z⟩
  | lam t ih =>
    refine ⟨?_,by intro l; cases l⟩
    intro l
    cases l with
    | lam p => exact ((ih g _ (simple_under w _)).1 p).lam
  | app f x l r =>
    have base (u : Head (.app f x)) : Prefix K (expense (.app f x)) (sub ρ (.app f x)) := by
      cases u with
      | app hf hx =>
        have y := (r g.2 ρ w).1 hx
        rcases (l g.1 ρ w).2 hf with z | z
        · exact z.app y
        · rw [sub]
          generalize sub ρ f = v at z ⊢
          cases z
          obtain ⟨t,p,q,j,k⟩ := y
          cases q with
          | base h => exact ⟨t,(Conv.beta (.var .vz) _).trans p,h,j,
              Nat.le_trans k (Nat.le_max_right _ _)⟩
    exact ⟨fun p => by cases p with | base h => exact (base h).base,fun h => .inl (base h)⟩

end Matching.Profile
