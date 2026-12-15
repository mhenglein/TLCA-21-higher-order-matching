import Init

/-!
Simply typed lambda calculus, with a rigid constant (A, i) for every type A and number i.
The context is a stack of types. Bound variables are de Bruijn indices.
-/
namespace Matching

inductive Ty where
  | atom (i : Nat)
  | arr (a b : Ty)
  deriving DecidableEq, Repr

infixr:60 " ⇒ " => Ty.arr

def Ty.result : Ty → Nat
  | .atom i => i
  | .arr _ b => b.result

def Ty.order : Ty → Nat
  | .atom _ => 1
  | .arr a b => max (a.order + 1) b.order

abbrev Ctx := List Ty

inductive Var : Ctx → Ty → Type where
  | vz : Var (a :: Γ) a
  | vs : Var Γ a → Var (b :: Γ) a

inductive Tm : Ctx → Ty → Type where
  | var : Var Γ a → Tm Γ a
  | con (i : Nat) : Tm Γ a
  | app : Tm Γ (a ⇒ b) → Tm Γ a → Tm Γ b
  | lam : Tm (a :: Γ) b → Tm Γ (a ⇒ b)

section
variable {Γ Δ Ξ : Ctx} {a b c : Ty}
abbrev Ren (Γ Δ : Ctx) := ∀ {a}, Var Γ a → Var Δ a
abbrev Sub (Γ Δ : Ctx) := ∀ {a}, Var Γ a → Tm Δ a

def shift : Ren Γ (a :: Γ) := fun x => .vs x
def rlift (ρ : Ren Γ Δ) : Ren (b :: Γ) (b :: Δ)
  | _, .vz => .vz
  | _, .vs i => .vs (ρ i)

def ren {Γ Δ : Ctx} {a : Ty} (ρ : Ren Γ Δ) : Tm Γ a → Tm Δ a
  | .var x => .var (ρ x)
  | .con i => .con i
  | .app f s => .app (ren ρ f) (ren ρ s)
  | .lam t => .lam (ren (rlift ρ) t)

def slift (σ : Sub Γ Δ) : Sub (b :: Γ) (b :: Δ)
  | _, .vz => .var .vz
  | _, .vs i => ren shift (σ i)

def sub {Γ Δ : Ctx} {a : Ty} (σ : Sub Γ Δ) : Tm Γ a → Tm Δ a
  | .var x => σ x
  | .con i => .con i
  | .app f s => .app (sub σ f) (sub σ s)
  | .lam t => .lam (sub (slift σ) t)

def push (s : Tm Δ a) (σ : Sub Γ Δ) : Sub (a :: Γ) Δ
  | _, .vz => s
  | _, .vs x => σ x

def vars : Sub Γ Γ := fun x => .var x
def single (s : Tm Γ a) : Sub (a :: Γ) Γ := push s vars
def empty : Sub [] Δ := fun x => nomatch x

end

/-- The syntactic equality to be decided. Variables carry their binder index, so
    alpha conversion is implicit. Substitution closure is explicit. -/
inductive Conv : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a → Prop where
  | refl (t : Tm Γ a) : Conv t t
  | symm {t u : Tm Γ a} : Conv t u → Conv u t
  | trans {s t u : Tm Γ a} : Conv s t → Conv t u → Conv s u
  | app {f g : Tm Γ (a ⇒ b)} {s t : Tm Γ a} : Conv f g → Conv s t →
      Conv (.app f s) (.app g t)
  | lam {t u : Tm (a :: Γ) b} : Conv t u → Conv (.lam t) (.lam u)
  | beta (t : Tm (a :: Γ) b) (s : Tm Γ a) : Conv (.app (.lam t) s) (sub (single s) t)
  | eta (f : Tm Γ (a ⇒ b)) : Conv f (.lam (.app (ren shift f) (.var .vz)))
  | rename (ρ : Ren Γ Δ) {t u : Tm Γ a} : Conv t u → Conv (ren ρ t) (ren ρ u)
  | subst (σ : Sub Γ Δ) {t u : Tm Γ a} : Conv t u → Conv (sub σ t) (sub σ u)

variable {Γ Δ Ξ : Ctx} {a b c : Ty}

theorem ren_id (t : Tm Γ a) : ren (fun x => x) t = t := by
  induction t with
  | var | con => rfl
  | app _ _ ih ih' => simp only [ren, ih, ih']
  | @lam a Γ b _ ih =>
    have h : @rlift Γ Γ a (fun x => x) = (fun _ x => x) := by
      funext _ x
      cases x <;> rfl
    simp only [ren, h, ih]

theorem ren_ren (t : Tm Γ a) (ρ : Ren Γ Δ) (τ : Ren Δ Ξ) :
    ren τ (ren ρ t) = ren (fun x => τ (ρ x)) t := by
  induction t generalizing Δ Ξ with
  | var | con => rfl
  | app _ _ ih ih' => simp only [ren, ih, ih']
  | @lam a Γ b _ ih =>
    simp only [ren, ih]
    congr 2
    funext _ x
    cases x <;> rfl

theorem sub_ren (t : Tm Γ a) (ρ : Ren Γ Δ) (σ : Sub Δ Ξ) :
    sub σ (ren ρ t) = sub (fun x => σ (ρ x)) t := by
  induction t generalizing Δ Ξ with
  | var | con => rfl
  | app _ _ ih ih' => simp only [ren, sub, ih, ih']
  | lam _ ih =>
    simp only [ren, sub, ih]
    congr 2
    funext _ x
    cases x <;> rfl

theorem ren_sub (t : Tm Γ a) (σ : Sub Γ Δ) (ρ : Ren Δ Ξ) :
    ren ρ (sub σ t) = sub (fun x => ren ρ (σ x)) t := by
  induction t generalizing Δ Ξ with
  | var | con => rfl
  | app _ _ ih ih' => simp only [ren, sub, ih, ih']
  | lam _ ih =>
    simp only [ren, sub, ih]
    congr 2
    funext _ x
    cases x with
    | vz => rfl
    | vs x => simp only [slift, ren_ren, shift, rlift]

theorem sub_sub (t : Tm Γ a) (σ : Sub Γ Δ) (τ : Sub Δ Ξ) :
    sub τ (sub σ t) = sub (fun x => sub τ (σ x)) t := by
  induction t generalizing Δ Ξ with
  | var | con => rfl
  | app _ _ ih ih' => simp only [sub, ih, ih']
  | lam _ ih =>
    simp only [sub, ih]
    congr 2
    funext _ x
    cases x with
    | vz => rfl
    | vs x => simp only [slift, sub_ren, ren_sub, shift]

theorem sub_id (t : Tm Γ a) : sub vars t = t := by
  induction t with
  | var | con => rfl
  | app _ _ ih ih' => simp only [sub, ih, ih']
  | @lam a Γ b _ ih =>
    have h : @slift Γ Γ a vars = @vars (a :: Γ) := by
      funext _ x
      cases x <;> rfl
    simp only [sub, h, ih]

theorem under_lam (t : Tm (a :: Γ) b) (σ : Sub Γ Δ) (ρ : Ren Δ Ξ) (s : Tm Ξ a) :
    sub (single s) (ren (rlift ρ) (sub (slift σ) t)) =
      sub (push s (fun x => ren ρ (σ x))) t := by
  rw [ren_sub, sub_sub]
  congr 1
  funext _ x
  cases x with
  | vz => rfl
  | vs x =>
    simp only [push, slift, ren_ren, sub_ren, rlift, shift, single, vars]
    exact (sub_ren (σ x) ρ vars).symm.trans (sub_id _)

-- Keep the original constructive list membership tests in this namespace.
-- Lean 4.36 otherwise uses order instances that depend on Classical.choice.
scoped instance (priority := high) lawfulNatBEq : LawfulBEq Nat where
  rfl := by simp [BEq.beq]
  eq_of_beq := of_decide_eq_true

scoped instance (priority := high) finBEq {n : Nat} : BEq (Fin n) :=
  instBEqOfDecidableEq

scoped instance (priority := high) lawfulFinBEq {n : Nat} : LawfulBEq (Fin n) :=
  instLawfulBEq

end Matching
