import Cellular

/-! Assign arbitrary bits to ground constants. Function constants
    ignore all arguments and return false. These interpretations are
    used only to recognize a specified leaf of a normal form. -/
namespace Matching.Cellular
open Ground Live
variable {Γ Δ Θ : Ctx} {a b : Ty} {i n : Nat}

abbrev Color := Nat → Nat → Bool

def paint (c : Color) : Constants Bits
  | .atom j, r => c j r
  | .arr a b, _ => zero (a ⇒ b)

theorem colored (c : Color) (a : Ty) (r : Nat) : Real a (paint c a r) := by
  cases a with
  | atom => exact .bit _ _
  | arr => exact real_zero _

def value (c : Color) (t : Tm Γ a) (e : Env Γ) := eval (paint c) (raw e) t

def FlatReal (C : Constants Bits) :=
  ∀ Γ a (t : Tm Γ a) (e : Env Γ), Real a (eval C (raw e) t)

def Related (i : Nat) (e f : Env Γ) :=
  ∀ {a} (x : Var Γ a), Le i a (e x).val (f x).val

theorem raise {e f : Env Γ} (s : Related i e f) {x y : D a} (h : Le i a x.val y.val) :
    Related i (add x e) (add y f) := by
  intro b j
  cases j with
  | vz => exact h
  | vs j => exact s j

theorem follow {A B : Constants Bits} (ha : FlatReal A) (hb : FlatReal B) (l : ∀ a r, Le i a (A a r) (B a r))
    (t : Tm Γ a) (e f : Env Γ) (p : Related i e f) :
    Le i a (eval A (raw e) t) (eval B (raw f) t) := by
  induction t with
  | var x => exact p x
  | con => exact l _ _
  | app t u ht hu =>
    have m := ht e f p
    exact m ⟨_,ha _ _ u e⟩ ⟨_,hb _ _ u f⟩ (hu e f p)
  | lam t ih =>
    intro x y h
    have z := ih _ _ (raise p (x := x) (y := y) h)
    rw [add_raw,add_raw] at z
    exact z

/-- Give the ground constants of a term ground variables in an extra
    context. The same syntax now works for every coloring. -/
def Supply (K : Sig) (Γ : Ctx) (s : Color → Env Γ) :=
  ∀ j r, (.atom j,r) ∈ K → ∃ x : Var Γ (.atom j), ∀ c, (s c x).val = c j r

def Plain (Γ : Ctx) (σ : Sub Γ []) :=
  ∀ {a} (x : Var Γ a), ∃ j r, a = .atom j ∧ σ x = .con r

theorem supply (K : Sig) :
    ∃ (Γ : Ctx) (σ : Sub Γ []) (s : Color → Env Γ),
      Plain Γ σ ∧ higher Γ = [] ∧ Supply K Γ s ∧
        ∀ c, ∀ {a} (x : Var Γ a), (s c x).val = value c (σ x) nil := by
  induction K with
  | nil =>
    refine ⟨[],empty,fun _ => nil,?_⟩
    refine ⟨?_,rfl,?_,?_⟩
    · intro _ x; cases x
    · intro _ _ h; cases h
    · intro _ _ x; cases x
  | cons p K ih =>
    obtain ⟨Γ,σ,s,r,l,y,z⟩ := ih
    obtain ⟨a,t⟩ := p
    cases a with
    | arr =>
      refine ⟨Γ,σ,s,r,l,?_,z⟩
      exact fun j r h => y j r (List.mem_cons.mp h |>.resolve_left (by intro q; cases q))
    | atom i =>
      let d := fun c : Color => @add Γ (.atom i) ⟨c i t,.bit _ _⟩ (s c)
      refine ⟨.atom i :: Γ,push (.con t) σ,d,?_,l,?_,?_⟩
      · intro b x
        cases x with
        | vz => exact ⟨i,t,rfl,rfl⟩
        | vs x => exact r x
      · intro j b h
        rcases List.mem_cons.mp h with q | m
        · cases q; exact ⟨.vz,fun _ => rfl⟩
        · obtain ⟨x,h⟩ := y _ _ m
          exact ⟨.vs x,h⟩
      · intro c b x
        cases x with
        | vz => rfl
        | vs x => exact z c x

theorem expose (t : Tm Γ a) (s : Color → Env Δ) (k : Supply (symbols t) Δ s)
    (ρ : Ren Γ Θ) (τ : Ren Δ Θ) :
    ∃ v : Tm Θ a, ∀ (c : Color) (e : Assignment Bits Γ) (f : Assignment Bits Θ),
      (∀ {b} (x : Var Γ b), f (ρ x) = e x) →
      (∀ {b} (x : Var Δ b), f (τ x) = (s c x).val) → eval off f v = eval (paint c) e t := by
  induction t generalizing Θ with
  | var x => exact ⟨.var (ρ x),fun _ _ _ h _ => h x⟩
  | @con Γ a r =>
    cases a with
    | arr => exact ⟨.con r,fun _ _ _ _ _ => rfl⟩
    | atom j =>
      obtain ⟨x,h⟩ := k j r List.mem_cons_self
      exact ⟨.var (τ x),fun c _ _ _ q => (q x).trans (h c)⟩
  | app g t l r =>
    obtain ⟨u,p⟩ := l (fun i j m => k i j (List.mem_append_left _ m)) ρ τ
    obtain ⟨v,q⟩ := r (fun i j m => k i j (List.mem_append_right _ m)) ρ τ
    exact ⟨.app u v,fun c e f m n => congr (p c e f m n) (q c e f m n)⟩
  | @lam a Γ b t ih =>
    obtain ⟨u,p⟩ := ih k (rlift (b := a) ρ) (fun x => .vs (τ x))
    refine ⟨.lam u,fun c e f m n => ?_⟩
    funext x
    have z := p c (extend x e) (extend x f) (by
      intro b i; cases i with
      | vz => rfl
      | vs i => exact m i) (fun j => n j)
    exact z

theorem combine_env (Γ Δ : Ctx) :
    ∃ (Θ : Ctx) (ρ : Ren Γ Θ) (τ : Ren Δ Θ), ∀ (e : Env Γ) (d : Env Δ),
      ∃ f : Env Θ, (∀ {a} (x : Var Γ a), f (ρ x) = e x) ∧
        ∀ {a} (x : Var Δ a), f (τ x) = d x := by
  induction Γ with
  | nil => exact ⟨Δ,(fun x => nomatch x),(fun x => x),fun _ d =>
      ⟨d,(by intro a x; cases x),fun _ => rfl⟩⟩
  | cons a Γ ih =>
    obtain ⟨Θ,ρ,τ,h⟩ := ih
    refine ⟨a :: Θ,rlift ρ,(fun x => .vs (τ x)),fun e d => ?_⟩
    obtain ⟨f,l,r⟩ := h (tail e) d
    refine ⟨add (e .vz) f,?_,r⟩
    intro b x
    cases x with
    | vz => rfl
    | vs x => exact l x

theorem value_real (c : Color) : FlatReal (paint c) := by
  intro Γ a t e
  obtain ⟨Δ,_,s,_,_,h,_⟩ := supply (symbols t)
  obtain ⟨Θ,ρ,τ,r⟩ := combine_env Γ Δ
  obtain ⟨f,l,m⟩ := r e (s c)
  obtain ⟨v,q⟩ := expose t s h ρ τ
  rw [← q c (raw e) (raw f) (fun x => congrArg Subtype.val (l x))
    (fun x => congrArg Subtype.val (m x))]
  exact run_real _ _

def give (c : Color) (t : Tm Γ a) (e : Env Γ) : D a :=
  ⟨value c t e,value_real c _ _ _ _⟩

theorem same (c : Color) (i : Nat) (t : Tm Γ a) (e f : Env Γ) (p : Related i e f) :
    Le i a (value c t e) (value c t f) :=
  follow (value_real c) (value_real c) (fun b r => (colored c b r).self i) t e f p

theorem brighter (c : Color) (i : Nat) (t : Tm Γ a) (e : Env Γ) :
    Le i a (run t e) (value c t e) := by
  refine follow (fun _ _ => run_real) (value_real c) ?_ t e e
    (fun x => (e x).property.self _)
  intro a r
  cases a with
  | atom => exact fun _ h => False.elim (Bool.false_ne_true h)
  | arr => exact le_zero _ _

end Matching.Cellular
