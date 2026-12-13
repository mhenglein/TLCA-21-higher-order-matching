import Syntax

namespace Matching

/-- A full function-space interpretation. The base sets may differ. -/
def Val (D : Nat → Type) : Ty → Type
  | .atom i => D i
  | .arr a b => Val D a → Val D b

abbrev Assignment (D : Nat → Type) (Γ : Ctx) := ∀ {a}, Var Γ a → Val D a
abbrev Constants (D : Nat → Type) := ∀ a, Nat → Val D a

variable {Γ Δ : Ctx} {a b : Ty} {D : Nat → Type}

def extend (s : Val D a) (e : Assignment D Γ) : Assignment D (a :: Γ)
  | _, .vz => s
  | _, .vs i => e i

def eval (C : Constants D) {Γ : Ctx} {a : Ty} (e : Assignment D Γ) : Tm Γ a → Val D a
  | .var x => e x
  | .con i => C _ i
  | .app f s => (eval C e f) (eval C e s)
  | .lam t => fun u => eval C (extend u e) t

variable (C : Constants D)
theorem eval_ren (t : Tm Γ a) (ρ : Ren Γ Δ) (e : Assignment D Δ) :
    eval C e (ren ρ t) = eval C (fun x => e (ρ x)) t := by
  induction t generalizing Δ with
  | var | con => rfl
  | app _ _ ih ih' => simp only [ren, eval, ih, ih']
  | lam _ ih =>
    simp only [ren, eval, ih]
    funext v
    congr 1
    funext _ i
    cases i <;> rfl

theorem eval_sub (t : Tm Γ a) (σ : Sub Γ Δ) (e : Assignment D Δ) :
    eval C e (sub σ t) = eval C (fun x => eval C e (σ x)) t := by
  induction t generalizing Δ with
  | var | con => rfl
  | app _ _ ih ih' => simp only [sub, eval, ih, ih']
  | lam _ ih =>
    simp only [sub, eval, ih]
    funext v
    congr 1
    funext _ i
    cases i with
    | vz => rfl
    | vs i => simp only [slift, eval_ren, extend, shift]

theorem Conv.semantic {t u : Tm Γ a} (h : Conv t u) (e : Assignment D Γ) :
    eval C e t = eval C e u := by
  induction h with
  | refl => rfl
  | symm _ ih => exact (ih e).symm
  | trans _ _ ih ih' => exact (ih e).trans (ih' e)
  | app _ _ ih ih' => simp only [eval, ih, ih']
  | lam _ ih => exact funext fun v => ih (extend v e)
  | beta t s =>
    rw [eval_sub]
    change eval C (extend (eval C e s) e) t = _
    congr 1
    funext _ i
    cases i <;> rfl
  | eta f =>
    simp only [eval, eval_ren, shift, extend]
  | rename _ _ ih => rw [eval_ren, eval_ren, ih]
  | subst _ _ ih => rw [eval_sub, eval_sub, ih]

end Matching
