import LoftShade

namespace Matching.Loft

open Exposure (normal correct)
open SelectorUse (hold)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k : Nat}

/-- Test positive information on all syntactic arguments, with
possible extra free names. -/
def Below (d : Nat) : (a : Ty) → {Γ : Ctx} → Tm Γ a → Tm Γ a → Prop
  | .atom _, _, t, u => Clear d t → Conv t u
  | a ⇒ b, Γ, f, g => ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (x y : Tm Δ a), Below d a x y →
      Below d b (.app (ren ρ f) x) (.app (ren ρ g) y)

def SameHead (d : Nat) (f g : Tm Γ a) :=
  ∃ t, Conv f t ∧ Head t ∧ ((∀ c, (c,d) ∉ symbols t) → Conv f g)

variable {t u x y : Tm Γ a} {f g : Tm Γ (a ⇒ b)}

theorem Below.rename (p : Below d a t u) (ρ : Ren Γ Δ) :
    Below d a (ren ρ t) (ren ρ u) := by
  cases a with
  | atom => exact fun z => (p ((Clear.ren ρ).mp z)).rename ρ
  | arr =>
    intro _ τ x y q
    rw [ren_ren,ren_ren]
    exact p _ x y q

theorem Below.app (p : Below d (a ⇒ b) f g) (q : Below d a t u) :
    Below d b (.app f t) (.app g u) := by
  have e := p (fun x => x) _ _ q
  rwa [ren_id,ren_id] at e

theorem Below.conv (p : Below d a t u) (e : Conv t x) (l : Conv u y) : Below d a x y := by
  induction a generalizing Γ with
  | atom => exact fun z => e.symm.trans ((p (z.conv e.symm)).trans l)
  | arr _ _ _ ih =>
    exact fun ρ _ _ h => ih (p ρ _ _ h) ((e.rename ρ).app (.refl _)) ((l.rename ρ).app (.refl _))

theorem SameHead.rename (p : SameHead d t u) (ρ : Ren Γ Δ) :
    SameHead d (ren ρ t) (ren ρ u) := by
  obtain ⟨v,h,l,g⟩ := p
  exact ⟨_,h.rename ρ,(Exposure.rename _ _).2.2.2 l,fun q =>
    (g (by rwa [(Exposure.rename _ _).2.1] at q)).rename ρ⟩

theorem SameHead.use (p : SameHead d f g) (h : Clear d t → Conv t u) :
    SameHead d (.app f t) (.app g u) := by
  obtain ⟨v,w,l,f⟩ := p
  exact ⟨_,w.app (correct t).1,.app l (correct t).2,fun k =>
    (f (fun c m => k c (List.mem_append_left _ m))).app
      (h (fun c m => k c (List.mem_append_right _ m)))⟩

theorem SameHead.read (p : SameHead d t u) (z : Clear d t) : Conv t u := by
  obtain ⟨_,e,h,w⟩ := p
  exact w fun c l => (z.conv e) c ((Exposure.exposed h).2 l)

theorem forms (d : Nat) (a : Ty) :
    (∀ {Γ : Ctx} {t u : Tm Γ a}, Below d a t u → Clear d t → Conv t u) ∧
    (∀ {Γ : Ctx} {t u : Tm Γ a}, SameHead d t u → Below d a t u) := by
  induction a with
  | atom => exact ⟨fun h => h,fun h => h.read⟩
  | arr a b l r =>
    constructor
    · intro Γ t u p z
      have q := p shift (.var .vz) (.var .vz) (l.2 ⟨_,.refl _,.var _,fun _ => .refl _⟩)
      have g := (Clear.lam.mp (z.conv (Conv.eta _)))
      exact (Conv.eta t).trans ((Conv.lam (r.1 q g)).trans (Conv.eta u).symm)
    · intro Γ t u h Δ ρ v w p
      exact r.2 ((h.rename ρ).use (l.1 p))

end Matching.Loft
