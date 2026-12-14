import LoftSlots

namespace Matching.Loft

open SelectorUse (Family Pays)

/-- Both arguments and results may spend their entire head counts
on the support needed to preserve their normal forms. -/
def Protected : (a : Ty) → {Γ : Ctx} → Family Γ a → Prop
  | .atom _, _, v => Pays Long 0 v
  | a ⇒ b, Γ, f => ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (v : Family Δ a), Protected a v →
      Protected b (fun m => .app (ren ρ (f m)) (v m))

variable {Γ Δ : Ctx} {a b : Ty} {v w : Family Γ a} {f : Family Γ (a ⇒ b)}

theorem Protected.both (a : Ty) :
    (∀ {Γ : Ctx} {u : Family Γ a}, Protected a u → Pays Long 0 u) ∧
    (∀ {Γ : Ctx} {u : Family Γ a}, Pays Head 0 u → Protected a u) := by
  induction a with
  | atom =>
    refine ⟨fun z => z,?_⟩
    rintro _ _ ⟨t,L,g,w,e⟩
    exact ⟨_,L,Long.base g,w,e⟩
  | arr a b l r =>
    constructor
    · intro Γ u h
      have x : Protected a (fun _ => (.var .vz : Tm (a :: Γ) a)) :=
        l.2 ⟨_,[],.var _,Nat.zero_le _,fun _ _ => .refl _⟩
      obtain ⟨t,L,g,w,e⟩ := r.1 (h shift _ x)
      exact ⟨.lam t,L,.lam g,w,fun m y => (Conv.eta _).trans (.lam (e m y))⟩
    · intro Γ u h Δ ρ v p
      exact r.2 (Pays.app (Pays.weaken (q := false) h ρ) (l.1 p))

theorem Protected.read (p : Protected a v) : Pays Long 0 v := (both _).1 p

theorem Protected.neutral (p : Pays Head 0 v) : Protected a v := (both _).2 p

theorem Protected.rename (p : Protected a v) (ρ : Ren Γ Δ) :
    Protected a (fun m => ren ρ (v m)) := by
  cases a with
  | atom => exact Pays.weaken (q := true) p ρ
  | arr =>
    intro _ τ t h
    simp only [ren_ren]
    exact p _ t h

theorem Protected.app (p : Protected (a ⇒ b) f) (q : Protected a v) :
    Protected b (fun m => .app (f m) (v m)) := by
  have e := p (fun x => x) _ q
  simp only [ren_id] at e
  exact e

theorem Protected.change (p : Protected a v) (e : ∀ m, Conv (w m) (v m)) :
    Protected a w := by
  induction a generalizing Γ with
  | atom =>
    obtain ⟨t,L,g,k,h⟩ := p.read
    exact ⟨t,L,g,k,fun m y => (e m).trans (h m y)⟩
  | arr _ _ _ ih =>
    intro Δ ρ x h
    exact ih (p ρ _ h) (fun m => (Conv.rename ρ (e m)).app (.refl _))

theorem Protected.lam {x : Family (a :: Γ) b}
    (h : ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (v : Family Δ a), Protected a v →
      Protected b (fun m => sub (single (v m)) (ren (rlift ρ) (x m)))) :
    Protected (a ⇒ b) (fun m => .lam (x m)) := by
  intro Δ ρ v p
  exact (h ρ _ p).change (fun _ => .beta _ _)

end Matching.Loft
