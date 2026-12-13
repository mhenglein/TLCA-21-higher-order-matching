import Whole

/-! A binary observation. All rigid heads give false. A distinguished
    ground parameter can supply true. Quantify over values generated
    by terms with either bit available as a ground input. -/
namespace Matching.Cellular

abbrev Bits (_ : Nat) := Bool
abbrev V := Val Bits

def zero : (a : Ty) → V a
  | .atom _ => false
  | .arr _ b => fun _ => zero b

def off : Constants Bits := fun a _ => zero a

inductive Real : (a : Ty) → V a → Prop
  | bit (j : Nat) (b : Bool) : Real (.atom j) b
  | term {Γ : Ctx} {a : Ty} (t : Tm Γ a) (e : Assignment Bits Γ)
      (h : ∀ {b} (i : Var Γ b), Real b (e i)) : Real a (eval off e t)

abbrev D (a : Ty) := {v : V a // Real a v}
abbrev Env (Γ : Ctx) := ∀ {a}, Var Γ a → D a

variable {Γ Δ : Ctx} {a b : Ty} {i j : Nat}

def raw (e : Env Γ) : Assignment Bits Γ := fun x => (e x).val
def tail (e : Env (a :: Γ)) : Env Γ := fun x => e (.vs x)
def nil : Env [] := fun i => nomatch i

def add (u : D a) (e : Env Γ) : Env (a :: Γ)
  | _, .vz => u
  | _, .vs j => e j

theorem split (e : Env (a :: Γ)) : @add Γ a (e .vz) (tail e) = @e := by
  funext _ x; cases x <;> rfl

theorem add_raw (e : Env Γ) (u : D a) :
    @raw (a :: Γ) (add u e) = @extend Γ a Bits u.val (raw e) := by
  funext _ x; cases x <;> rfl

def run (t : Tm Γ a) (e : Env Γ) := eval off (raw e) t

theorem run_real (t : Tm Γ a) (e : Env Γ) : Real a (run t e) :=
  .term t _ (fun i => (e i).property)

def evalD (t : Tm Γ a) (e : Env Γ) : D a := ⟨run t e,run_real t e⟩

theorem run_lam (t : Tm (a :: Γ) b) (e : Env Γ) (u : D a) :
    run (.lam t) e u.val = run t (add u e) := by
  rw [run,run,add_raw]
  rfl

theorem real_zero (a : Ty) : Real a (zero a) :=
  run_real (.con 0 : Tm [] a) nil

theorem Real.ap {f : V (a ⇒ b)} {x : V a} (h : Real (a ⇒ b) f) (k : Real a x) :
    Real b (f x) :=
  run_real (.app (.var .vz) (.var (.vs .vz)) : Tm [a ⇒ b,a] b)
    (add ⟨f,h⟩ (add ⟨x,k⟩ nil))

def Imp (p q : Bool) := p = true → q = true

def Le (i : Nat) : (a : Ty) → V a → V a → Prop
  | .atom j, p, q => j = i → Imp p q
  | .arr a b, f, g => ∀ x y : D a, Le i a x.val y.val → Le i b (f x.val) (g y.val)

theorem le_zero (i : Nat) (a : Ty) : Le i a (zero a) (zero a) := by
  induction a with
  | atom => exact fun _ h => h
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem monotone (t : Tm Γ a) (e f : Env Γ)
    (h : ∀ {b} (x : Var Γ b), Le i b (e x).val (f x).val) :
    Le i a (run t e) (run t f) := by
  induction t with
  | var x => exact h x
  | con => exact le_zero _ _
  | app g x l r => exact (l e f h) (evalD x e) (evalD x f) (r e f h)
  | lam t ih =>
    rw [Le]
    intro x y l
    rw [run_lam,run_lam]
    apply ih
    intro b j
    cases j with
    | vz => exact l
    | vs j => exact h j

theorem Real.self {v : V a} (h : Real a v) (i : Nat) : Le i a v v := by
  induction h with
  | bit => exact fun _ h => h
  | term t e g ih =>
    let f : Env _ := fun j => ⟨e j,g j⟩
    exact monotone t f f ih

theorem chain {x y z : V a} (p : Le i a x y) (q : Le i a y z) : Le i a x z := by
  induction a with
  | atom => exact fun h e => q h (p h e)
  | arr a b _ ih =>
    rw [Le] at *
    exact fun u v r => ih (p u u (u.property.self i)) (q u v r)

theorem promote {f g : V (a ⇒ b)} (hg : Real (a ⇒ b) g)
    (p : ∀ x : D a, Le i b (f x.val) (g x.val)) : Le i (a ⇒ b) f g := by
  intro x y l
  exact chain (p x) (hg.self i x y l)

theorem ignored {f g : V a} (ne : a.result ≠ i) : Le i a f g := by
  induction a with
  | atom => exact fun eq => False.elim (ne eq)
  | arr _ _ _ ih => exact fun _ _ _ => ih ne

end Matching.Cellular
