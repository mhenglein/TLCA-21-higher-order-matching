import ChoiceMarkers

/-! The two observations are tests by ordinary open arguments.
They can be packed under a shared binder for the inaccessible
names f, g and x. -/
namespace Matching.Choice

open Examples
open Counting (R D)

abbrev Want := Duo ⇒ R ⇒ R ⇒ A
abbrev Rigids := [A,D,D]

def kTerm : Tm Rigids R :=
  .lam (.app (.var (.vs (.vs (.vs .vz)))) (.app (.var .vz) (.var (.vs .vz))))

def kAgain : Tm Rigids R :=
  .lam (.app (.var .vz) (.app (.var .vz) (.var (.vs .vz))))

def lTerm : Tm Rigids R :=
  .lam (.app (.var (.vs (.vs .vz))) (.app (.var .vz) (.con 0)))

def inner : Tm Rigids A := .app (.var (.vs .vz)) (.var .vz)
def outer : Tm Rigids A := .app (.var (.vs (.vs .vz))) inner

def up : Ren [] Rigids := fun j => nomatch j

def call (t : Tm [] Want) (a : Tm Rigids Duo) (k : Tm Rigids R) : Tm Rigids A :=
  .app (.app (.app (ren up t) a) k) lTerm

def useBoth : Tm [] Want :=
  .lam (.lam (.lam (.app (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))) (.var .vz))))

theorem works :
    Conv (call useBoth leftDuo kTerm) outer ∧
    Conv (call useBoth rightDuo kAgain) inner := ⟨conv_iff.mpr rfl,conv_iff.mpr rfl⟩

theorem open_call (t : Tm [] Want) (a : Tm Rigids Duo) (k : Tm Rigids R) :
    nf (call t a k) = mean t (eval rigid reflectVars a) (eval rigid reflectVars k) l 3 := by
  have e : eval rigid reflectVars (ren up t) = mean t := by
    rw [eval_ren]
    unfold mean
    congr 1
    funext _ j; cases j
  erw [nf,call,eval,eval,eval,e]
  rfl

def constantTerm : {Γ : Ctx} → (a : Ty) → Tm Γ (.atom a.result) → Tm Γ a
  | _, .atom _, t => t
  | _, .arr _ b, t => .lam (constantTerm b (ren shift t))

theorem evaluates {Γ : Ctx} (a : Ty) (e : Assignment Tree Γ) (t : Tm Γ (.atom a.result)) :
    eval rigid e (constantTerm a t) = constant (eval rigid e t) a := by
  induction a generalizing Γ with
  | atom => rfl
  | arr a b _ ih =>
    funext v
    change eval rigid (extend v e) (constantTerm b (ren shift t)) = constant (eval rigid e t) b
    erw [ih (extend v e) (ren shift t),eval_ren]
    rfl

theorem projection_term {a : Ty} {v : Obj a} (h : Projection a v) :
    ∃ t : Tm [] a, mean t = v := by
  induction h with
  | here b =>
    refine ⟨.lam (constantTerm b (.var .vz)),?_⟩
    funext s
    exact evaluates _ (extend s reflectVars) (.var .vz)
  | next c _ ih =>
    obtain ⟨t,rfl⟩ := ih
    refine ⟨.lam (ren shift t),?_⟩
    funext x
    change eval rigid (extend x reflectVars) (ren shift t) = mean t
    rw [eval_ren]
    unfold mean
    congr 1

end Matching.Choice
