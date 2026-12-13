import Tables

/-! A one-sided observation relation. Only successful observations on the
    left must be preserved. Function tests use syntactic arguments in open
    contexts extended by level-preserving weakenings. -/
namespace Matching.Positive

variable {F : Frame} {a b : Ty} {Γ Δ Θ : Ctx}

def Extends (p q : Option Code) := ∀ c, p = some c → q = some c

def Preserves (F : Frame) : (a : Ty) → Ctx → F.Value a → F.Value a → Prop
  | .atom _, Γ, x, y => ∀ {Δ : Ctx} (ρ : Ren Γ Δ), Weak ρ →
      Extends (F.read x Δ.length) (F.read y Δ.length)
  | .arr a b, Γ, f, g => ∀ {Δ : Ctx} (ρ : Ren Γ Δ), Weak ρ → ∀ u v : Tm Δ a,
      Preserves F a Δ (F.denote u) (F.denote v) →
      Preserves F b Δ (f (F.denote u)) (g (F.denote v))

variable {x y z : F.Value a}

theorem later (p : Preserves F a Γ x y) (ρ : Ren Γ Δ) (h : Weak ρ) :
    Preserves F a Δ x y := by
  cases a <;> rw [Preserves] at p ⊢ <;> exact fun τ q => p _ (h.comp q)

theorem kept (F : Frame) (t : Tm Γ a) (ρ : Ren Γ Δ) (h : Weak ρ) :
    F.denote (ren ρ t) = F.denote t := by
  unfold Frame.denote
  rw [eval_ren]
  congr 1
  funext _ i
  simp only [Frame.env,h i]

def Printed (Γ : Ctx) (s t : Frame.PartialCode) :=
  ∀ {Δ : Ctx} (ρ : Ren Γ Δ), Weak ρ → Extends (s Δ.length) (t Δ.length)

theorem extends_app {p q r s : Option Code} (a : Ty) (h : Extends p q) (k : Extends r s) :
    Extends (Frame.combine a p r) (Frame.combine a q s) := by
  intro c m
  cases p with
  | none => cases m
  | some l =>
    cases r with
    | none => cases m
    | some d => rw [h l rfl,k d rfl]; exact m

theorem view (F : Frame) (a : Ty) :
    (∀ {Γ : Ctx} (x y : F.Value a), Preserves F a Γ x y →
        Extends ((F.view a).down x Γ.length) ((F.view a).down y Γ.length)) ∧
    (∀ {Γ : Ctx} (s t : Frame.PartialCode), Printed Γ s t →
        Preserves F a Γ ((F.view a).up s) ((F.view a).up t)) := by
  induction a with
  | atom _ =>
    constructor
    · intro Γ x y h
      rw [Preserves] at h
      exact h _ weak_id
    · intro Γ s t h
      rw [Preserves]
      intro Δ ρ p c m
      obtain ⟨l,q,g⟩ := (F.clipped _ _ _).mp m
      exact (F.clipped _ _ _).mpr ⟨l,h ρ p _ q,g⟩
  | arr a b ha hb =>
    constructor
    · intro Γ x y h c q
      rw [Preserves] at h
      let v : Tm (a :: Γ) a := .var .vz
      have k : Preserves F a (a :: Γ) (F.denote v) (F.denote v) :=
        ha.2 (fun _ => some (.var Γ.length)) _ (fun _ _ _ p => p)
      have g := hb.1 _ _ (h shift weak_shift v v k)
      change ((F.view b).down (x (F.denote v)) (a :: Γ).length).map Code.lam = some c at q
      obtain ⟨d,r,rfl⟩ := Option.map_eq_some_iff.mp q
      exact Option.map_eq_some_iff.mpr ⟨d,g _ r,rfl⟩
    · intro Γ s t h
      rw [Preserves]
      intro Δ ρ p u v k
      refine hb.2 (fun n => Frame.combine a (s n) ((F.view a).down (F.denote u) n))
        (fun n => Frame.combine a (t n) ((F.view a).down (F.denote v) n)) ?_
      intro Ξ τ q
      exact extends_app a (h _ (p.comp q)) (ha.1 _ _ (later k τ q))

theorem term (F : Frame) (t : Tm Γ a) (σ τ : Sub Γ Δ)
    (h : ∀ {b} (i : Var Γ b), Preserves F b Δ (F.denote (σ i)) (F.denote (τ i))) :
    Preserves F a Δ (F.denote (sub σ t)) (F.denote (sub τ t)) := by
  induction t generalizing Δ with
  | var i => exact h i
  | @con Γ a i =>
    exact (view F a).2 (fun _ => some (.con i)) (fun _ => some (.con i))
      (fun _ _ _ p => p)
  | app f u ihf ihu =>
    have p := @ihf Δ σ τ h
    rw [Preserves] at p
    exact p _ weak_id _ _ (ihu σ τ h)
  | @lam a Γ b t ih =>
    rw [Preserves]
    intro Ξ ρ p u v k
    have lift (δ : Sub Γ Δ) (w : Tm Ξ a) :
        (F.denote (sub δ (.lam t))) (F.denote w) =
        F.denote (sub (push w (fun i => ren ρ (δ i))) t) := by
      have z := kept F (sub δ (.lam t)) ρ p
      rw [← z]
      have beta := Conv.beta (ren (rlift ρ) (sub (slift δ) t)) w
      rw [under_lam] at beta
      exact beta.semantic F.interp F.env
    rw [lift,lift]
    apply ih
    intro c i
    cases i with
    | vz => exact k
    | vs i =>
      simp only [push,kept F _ ρ p]
      exact later (h i) ρ p

theorem identity (F : Frame) (u : Tm Γ a) :
    Preserves F a Γ (F.denote u) (F.denote u) := by
  have h : ∀ {b} (i : Var Γ b), Preserves F b Γ (F.denote (vars i)) (F.denote (vars i)) :=
    fun i => (view F _).2 (fun _ => some (.var i.level)) _ (fun _ _ _ p => p)
  have p := term F u vars vars h
  rwa [sub_id] at p

theorem transitive (p : Preserves F a Γ x y) (q : Preserves F a Γ y z) :
    Preserves F a Γ x z := by
  induction a generalizing Γ with
  | atom _ =>
    rw [Preserves] at p q ⊢
    exact fun ρ h c e => q ρ h c (p ρ h c e)
  | arr a b _ ih =>
    rw [Preserves] at p q ⊢
    exact fun ρ h u v e => ih (p ρ h u u (identity F u)) (q ρ h u v e)

theorem replace {P : Problem} {σ τ : Candidate P} (s : Solves P σ)
    (p : ∀ {a} (i : Var P.unknowns a),
      Preserves (frame P.rhs) a [] ((frame P.rhs).denote (σ i)) ((frame P.rhs).denote (τ i))) :
    Solves P τ := by
  let F := frame P.rhs
  have h := (view F _).1 _ _ (term F P.lhs σ τ p)
  have w : F.denote (sub σ P.lhs) = F.denote P.rhs := s.semantic _ _
  rw [w] at h
  have q := h _ ((F.accurate_nf P.rhs).2 ⟨fun _ m => m,Nat.lt_succ_self _⟩)
  exact conv_iff.mpr (((F.accurate_nf _).1 _ q).symm)

end Matching.Positive
