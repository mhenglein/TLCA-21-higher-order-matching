import CallbackReal

namespace Matching.Callback

abbrev Env (Γ : Ctx) := ∀ {a}, Var Γ a → Point a

variable {Γ Δ : Ctx} {a b : Ty} {d : Nat} {x : Point a} {e : Env Γ}
  {c : Bool}

def extendBy (x : Point a) (e : Env Γ) : Env (a :: Γ)
  | _, .vz => x
  | _, .vs i => e i

def names (c : Bool) : Env Γ := fun {a} i => up a c (plain (fun _ => .var i.level))

def price (c : Bool) : Constants Paper := fun a _ => (view a).up c .name

def value (c : Bool) (e : Env Γ) (t : Tm Γ a) : Point a :=
  ⟨eval (price c) (fun i => (e i).1) t,
    fun s => eval rigid (fun i => (e i).2 s) t⟩

theorem value_app (e : Env Γ) (f : Tm Γ (a ⇒ b)) (t : Tm Γ a) :
    value c e (.app f t) = ap (value c e f) (value c e t) := rfl

theorem value_lam (e : Env Γ) (t : Tm (a :: Γ) b) (x : Point a) :
    ap (value c e (.lam t)) x = value c (extendBy x e) t := by
  have q : @extend Γ a Paper x.1 (fun i => (e i).1) =
      (fun _ i => (extendBy x e i).1) := by
    funext _ i; cases i <;> rfl
  have u (s : Supply) : @extend Γ a Tree (x.2 s) (fun i => (e i).2 s) =
      (fun _ i => (extendBy x e i).2 s) := by
    funext _ i; cases i <;> rfl
  simp only [ap,value,eval,q,u]

theorem value_sub (e : Env Δ) (t : Tm Γ a) (σ : Sub Γ Δ) :
    value c e (sub σ t) = value c (fun i => value c e (σ i)) t := by
  simp only [value,eval_sub]

theorem value_ren (e : Env Δ) (t : Tm Γ a) (ρ : Ren Γ Δ) :
    value c e (ren ρ t) = value c (fun i => e (ρ i)) t := by
  simp only [value,eval_ren]

theorem value_conv {t u : Tm Γ a} (h : Conv t u) (c : Bool) (e : Env Γ) :
    value c e t = value c e u := by
  simp only [value,h.semantic]

theorem lift_value {w : Map} {f : Env Γ}
    (p : ∀ {b} (i : Var Γ b), Lift w b (e i) (f i)) (c : Bool) (t : Tm Γ a) :
    Lift w a (value c e t) (value c f t) := by
  induction t with
  | var i => exact p i
  | con i => exact (lift_view w _).1 c _ _ (linked_plain _ (fun _ => .con i))
  | app _ _ ih iu =>
    have h := ih p
    rw [Lift] at h
    exact h _ _ (iu p)
  | lam _ ih =>
    rw [Lift]
    intro u v g
    rw [value_lam,value_lam]
    apply ih
    intro _ i
    cases i with
    | vz => exact g
    | vs i => exact p i

def Ready (d : Nat) (e : Env Γ) := ∀ {b} (i : Var Γ b), Real b d (e i)

theorem real_value (h : Ready d e) (c : Bool) (t : Tm Γ a) : Real a d (value c e t) := by
  induction t generalizing d with
  | var i => exact h i
  | con i => exact real_rigid _ _ c (fun _ => .con i)
  | app _ _ ih iu => exact (ih h).apply (iu h)
  | lam t ih =>
    rw [Real]
    refine ⟨fun w f => lift_value (fun i => (h i).natural w f) c _,?_⟩
    intro n p x g
    rw [value_lam]
    apply ih
    intro _ i
    cases i with
    | vz => exact g
    | vs i => exact (h i).more p

theorem ready_names (Γ : Ctx) (d : Nat) (c : Bool) : Ready d (names (Γ := Γ) c) :=
  fun i => real_rigid _ _ c (fun _ => .var i.level)

theorem readback (c : Bool) (s : Supply) (t : Tm Γ a) :
    (down a (value c (names c) t)).2 s Γ.length = nf t := rfl

end Matching.Callback
