import Generate

namespace Matching

variable {Γ Δ : Ctx} {a b : Ty} {K : Sig}

/-- A term which ignores all arguments and returns the spare constant
    of the *result* atom. This needs an inhabited supply at every atom. -/
def spare : (Γ : Ctx) → (a : Ty) → Tm Γ a
  | _, .atom _ => .con 0
  | Γ, .arr a b => .lam (spare (a :: Γ) b)

theorem ren_spare (ρ : Ren Γ Δ) (a : Ty) : ren ρ (spare Γ a) = spare Δ a := by
  induction a generalizing Γ Δ with
  | atom => rfl
  | arr _ _ _ ih => simp only [spare, ren, ih]

theorem sub_spare (σ : Sub Γ Δ) (a : Ty) : sub σ (spare Γ a) = spare Δ a := by
  induction a generalizing Γ Δ with
  | atom => rfl
  | arr _ _ _ ih => simp only [spare, sub, ih]

theorem app_spare (t : Tm Γ a) : Conv (.app (spare Γ (a ⇒ b)) t) (spare Γ b) := by
  have h := Conv.beta (spare (a :: Γ) b) t
  rw [sub_spare] at h
  exact h

def symbols : {Γ : Ctx} → {a : Ty} → Tm Γ a → Sig
  | _, _, .var _ => []
  | _, a, .con i => [(a,i)]
  | _, _, .app f s => symbols f ++ symbols s
  | _, _, .lam t => symbols t

def trim (K : Sig) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _, _, .var x => .var x
  | Γ, a, .con i => if (a,i) ∈ K then .con i else spare Γ a
  | _, _, .app f s => .app (trim K f) (trim K s)
  | _, _, .lam t => .lam (trim K t)

theorem trim_fix {t : Tm Γ a} (h : symbols t ⊆ K) : trim K t = t := by
  induction t with
  | var => rfl
  | con i => exact ite_eq_left (h List.mem_cons_self)
  | app f s ih ih' =>
    rw [trim, ih (fun _ p => h (List.mem_append_left _ p)),
      ih' (fun _ p => h (List.mem_append_right _ p))]
  | lam t ih => exact congrArg Tm.lam (ih h)

theorem trim_ren (t : Tm Γ a) (ρ : Ren Γ Δ) :
    trim K (ren ρ t) = ren ρ (trim K t) := by
  induction t generalizing Δ with
  | var => rfl
  | con => simp only [ren, trim]; split <;> simp only [ren, ren_spare]
  | app _ _ ih ih' => simp only [trim, ren, ih, ih']
  | lam _ ih => simp only [trim, ren, ih]

theorem trim_sub (t : Tm Γ a) (σ : Sub Γ Δ) :
    trim K (sub σ t) = sub (fun x => trim K (σ x)) (trim K t) := by
  induction t generalizing Δ with
  | var => rfl
  | con => simp only [sub, trim]; split <;> simp only [sub, sub_spare]
  | app _ _ ih ih' => simp only [trim, sub, ih, ih']
  | lam _ ih =>
    simp only [trim, sub, ih]
    congr 2
    funext _ x
    cases x with
    | vz => rfl
    | vs => exact trim_ren _ _

theorem Conv.trimmed {t u : Tm Γ a} (e : Conv t u) (K : Sig) :
    Conv (trim K t) (trim K u) := by
  induction e with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | app _ _ ih ih' => exact .app ih ih'
  | lam _ ih => exact .lam ih
  | beta t s =>
    rw [trim_sub]
    have h : (fun {a} (x : Var _ a) => trim K (single s x)) =
        @single _ _ (trim K s) := by
      funext _ x
      cases x <;> rfl
    rw [h]
    exact .beta _ _
  | eta f =>
    simp only [trim, trim_ren]
    exact .eta _
  | rename ρ _ ih => rw [trim_ren, trim_ren]; exact ih.rename ρ
  | subst σ _ ih => rw [trim_sub, trim_sub]; exact ih.subst _

theorem compact (K : Sig) (t : Tm Γ a) :
    (Long t → ∃ u, Conv (trim K t) u ∧ Long u ∧ Uses K u) ∧
    (Head t → (∃ u, Conv (trim K t) u ∧ Head u ∧ Uses K u) ∨
      Conv (trim K t) (spare Γ a)) := by
  induction t with
  | var x =>
    constructor
    · intro l; cases l
      exact ⟨_, .refl _, .base (.var x), trivial⟩
    · exact fun _ => .inl ⟨_, .refl _, .var x, trivial⟩
  | @con Γ a i =>
    by_cases h : (a,i) ∈ K
    · rw [trim, ite_eq_left h]
      constructor
      · exact fun l => ⟨_, .refl _, l, Or.inl h⟩
      · exact fun l => .inl ⟨_, .refl _, l, Or.inl h⟩
    · rw [trim, ite_eq_right h]
      constructor
      · intro l; cases l
        exact ⟨_, .refl _, .base (.con _), Or.inr ⟨_,rfl,rfl⟩⟩
      · exact fun _ => .inr (.refl _)
  | lam t ih =>
    constructor
    · intro l; cases l with
      | lam p =>
        obtain ⟨u,e,hu,g⟩ := ih.1 p
        exact ⟨.lam u, .lam e, .lam hu, g⟩
    · intro h; cases h
  | @app Γ a b f s ihf ihs =>
    have step : Head (.app f s) →
        (∃ u, Conv (trim K (.app f s)) u ∧ Head u ∧ Uses K u) ∨
          Conv (trim K (.app f s)) (spare Γ b) := by
      intro h; cases h with
      | app hf hs =>
        obtain ⟨v,p,l,g⟩ := ihs.1 hs
        rcases ihf.2 hf with ⟨u,e,m,k⟩ | e
        · exact .inl ⟨.app u v,.app e p,.app m l,k,g⟩
        · exact .inr ((Conv.app e p).trans (app_spare v))
    refine ⟨?_,step⟩
    intro h; cases h with
    | base p =>
      rcases step p with ⟨u,e,m,k⟩ | e
      · exact ⟨u,e,.base m,k⟩
      · exact ⟨_,e,.base (.con _),Or.inr ⟨_,rfl,rfl⟩⟩

theorem small_alphabet (K : Sig) (t : Tm Γ a) :
    ∃ u, Conv (trim K t) u ∧ Long u ∧ Uses K u := by
  obtain ⟨s,e,l,_⟩ := normal_exists t
  obtain ⟨u,p,m,k⟩ := (compact K s).1 l
  exact ⟨u, (e.trimmed K).trans p, m, k⟩

theorem sub_congr (t : Tm Γ a) (σ τ : Sub Γ Δ)
    (h : ∀ {b} (x : Var Γ b), Conv (σ x) (τ x)) : Conv (sub σ t) (sub τ t) := by
  induction t generalizing Δ with
  | var x => exact h x
  | con => exact .refl _
  | app _ _ ih ih' => exact .app (ih σ τ h) (ih' σ τ h)
  | lam t ih =>
    apply Conv.lam
    apply ih
    intro b x
    cases x with
    | vz => exact .refl _
    | vs x => exact (h x).rename shift

end Matching
