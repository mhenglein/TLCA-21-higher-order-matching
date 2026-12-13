import Recolor

/-! A bare variable or constant at the end of the leading lambdas is
    identified by a single positive bit. Give every function head the
    constant false function and light up just the specified leaf. -/
namespace Matching.Cellular

variable {Γ Δ : Ctx} {a b : Ty} {i : Nat}

def terminal : Code → Bool
  | .lam t => terminal t
  | .app _ _ _ => false
  | _ => true

def ink (o : Code) : Color := fun _ r => decide (o = .con r)

def light (o : Code) : (a : Ty) → Code → D a
  | .atom j, v => ⟨decide (o = v),.bit j _⟩
  | a ⇒ b, _ => ⟨zero (a ⇒ b),real_zero _⟩

def lit (o : Code) : Env Γ := fun {a} x => light o a (.var x.level)

theorem applied (o : Code) (f : Tm Γ a) (h : Head f) :
    ∀ b c, a = b ⇒ c → value (ink o) f (lit o) = zero a := by
  induction f with
  | var | con => intro _ _ e; cases e; rfl
  | lam => cases h
  | @app Γ a b f t l _ =>
    cases h with
    | app y _ =>
      intro _ _ _
      have w := l y a b rfl
      unfold value at w ⊢
      rw [eval,w]; rfl

theorem leaf (t : Tm Γ (.atom i)) (l : Long t) (o : Code) :
    value (ink o) t (lit o) = true ↔ terminal (code t) = true ∧ o = code t := by
  cases l with
  | base z =>
    cases z with
    | var v =>
      change decide (o = .var v.level) = true ↔ true = true ∧ o = .var v.level
      simp
    | con r =>
      change decide (o = .con r) = true ↔ true = true ∧ o = .con r
      simp
    | app y _ =>
      rw [value,eval]
      have p := applied o _ y _ _ rfl
      unfold value at p
      rw [p]
      simp [zero,code,terminal]

def Tracks (v t : Tm Γ a) :=
  ∀ i c (e f : Env Γ), Related i e f → Le i a (value c v e) (value c t f)

theorem lam_value (v : Tm (a :: Γ) b) (c : Color) (e : Env Γ) (x : D a) :
    value c (.lam v) e x.val = value c v (add x e) := by
  rw [value,value,add_raw]; rfl

theorem tracks_body {v t : Tm (a :: Γ) b} (h : Tracks (.lam v) (.lam t)) : Tracks v t := by
  intro i c e f m
  have p := h i c (tail e) (tail f) (fun j => m (.vs j)) (e .vz) (f .vz) (m .vz)
  rw [lam_value,lam_value,split e,split f] at p
  exact p

theorem unique (v t : Tm Γ a) (l : Long v) (r : Long t) (p : Tracks v t)
    (z : terminal (code v) = true) : v = t := by
  induction a generalizing Γ with
  | atom i =>
    apply code_inj
    apply ((leaf t r (code v)).mp _).2
    exact p i (ink (code v)) (lit (code v)) (lit (code v))
      (fun j => ((lit (Γ := Γ) (code v) j).property.self i)) rfl
      ((leaf v l _).mpr ⟨z,rfl⟩)
  | arr a b _ ih =>
    cases l with
    | lam l =>
      cases r with
      | lam r => exact congrArg Tm.lam (ih _ _ l r (tracks_body p) z)

theorem observed (v t : Tm Γ a) (h : Tracks v t) (p : terminal (nf v) = true) :
    nf v = nf t := by
  obtain ⟨x,l,u,e⟩ := normal_exists v
  obtain ⟨y,r,w,d⟩ := normal_exists t
  have s : Tracks x y := by
    intro i c a b m
    unfold value
    rw [← l.semantic (paint c) (raw a),← r.semantic (paint c) (raw b)]
    exact h _ _ _ _ m
  rw [← e,← d,unique x y u w s (by rwa [e])]

def Better (σ τ : Sub Γ Δ) :=
  ∀ {a} (x : Var Γ a), Tracks (σ x) (τ x)

theorem better_term {σ τ : Sub Γ Δ} (p : Better σ τ) (v : Tm Γ a) :
    Tracks (sub σ v) (sub τ v) := by
  intro i c e f h
  rw [value,value,eval_sub,eval_sub]
  exact same c i v (fun j => give c (σ j) e) (fun j => give c (τ j) f) (fun x => p x _ _ e f h)

theorem better_lift {σ τ : Sub Γ Δ} (p : Better σ τ) (a : Ty) :
    Better (slift (b := a) σ) (slift τ) := by
  intro b x i c e f h
  cases x with
  | vz => exact h .vz
  | vs x =>
    simp only [slift,value,eval_ren]
    exact p x i c (tail e) (tail f) (fun j => h (.vs j))

end Matching.Cellular
