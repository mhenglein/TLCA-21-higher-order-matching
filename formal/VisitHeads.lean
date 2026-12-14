import RelayTerms
import StretchTop

namespace Matching.Visit

open Profile
open Saturation (Form)

open Visibility (heads)

def size (t : Tm Γ a) := heads (code t)

theorem positive (t : Tm Γ a) : 0 < size t := Choice.positive _

variable {Γ Δ : Ctx} {a b : Ty} {K : Sig} {m n : Nat}

def Small (K : Sig) (n : Nat) (t : Tm Γ a) :=
  ∃ u, Conv t u ∧ Long u ∧ Uses K u ∧ size u ≤ n

def Prefix (K : Sig) (n : Nat) (t : Tm Γ a) :=
  ∃ u, Conv t u ∧ Head u ∧ Uses K u ∧ size u ≤ n

theorem Small.lam {t : Tm (a :: Γ) b} (h : Small K m t) :
    Small K m (.lam t) := by
  obtain ⟨u,q,l,g,p⟩ := h
  exact ⟨_,.lam q,.lam l,g,p⟩

theorem Prefix.base {i : Nat} {t : Tm Γ (.atom i)} (h : Prefix K m t) :
    Small K m t := by
  obtain ⟨u,q,l,g,p⟩ := h
  exact ⟨u,q,.base l,g,p⟩

theorem Prefix.app {f : Tm Γ (a ⇒ b)} {t : Tm Γ a}
    (h : Prefix K m f) (p : Small K n t) :
    Prefix K (m + n) (.app f t) := by
  obtain ⟨u,r,l,g,w⟩ := h
  obtain ⟨v,s,k,j,d⟩ := p
  exact ⟨_,.app r s,.app l k,⟨g,j⟩,Nat.add_le_add w d⟩

theorem simple_term (t : Tm Γ a) (g : Uses K t) (ρ : Sub Γ Δ) (w : Simple ρ) :
    (Long t → Small K (size t) (sub ρ t)) ∧
    (Head t → Prefix K (size t) (sub ρ t) ∨ Idle (sub ρ t)) := by
  induction t generalizing Δ with
  | var j =>
    rw [sub]
    rcases w j with ⟨y,e⟩ | p
    · dsimp only at e
      rw [e]
      have z : Prefix K 1 (.var y) := ⟨_,.refl _,.var _,trivial,Nat.le_refl _⟩
      exact ⟨fun l => by cases l; exact z.base,fun _ => .inl z⟩
    · refine ⟨?_,fun _ => .inr p⟩
      intro l
      cases l
      dsimp only at p
      generalize ρ j = z at p
      cases p
  | @con Γ a i =>
    have z : Prefix K 1 (.con i : Tm Δ a) := ⟨_,.refl _,.con _,g,Nat.le_refl _⟩
    exact ⟨fun l => by cases l; exact z.base,fun _ => .inl z⟩
  | lam t ih =>
    refine ⟨?_,by intro l; cases l⟩
    intro l
    cases l with
    | lam p => exact ((ih g _ (simple_under w _)).1 p).lam
  | app f x l r =>
    have base (u : Head (.app f x)) : Prefix K (size (.app f x)) (sub ρ (.app f x)) := by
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
              Nat.le_trans k (Nat.le_add_left _ _)⟩
    exact ⟨fun p => by cases p with | base h => exact (base h).base,fun h => .inl (base h)⟩

end Matching.Visit
