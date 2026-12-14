import StretchPath
import ChoiceSplit

namespace Matching.StretchOps

open Callback
open TraceCut (Trial)
open Choice (left right)

variable {Γ Δ : Ctx} {a b : Ty} {B : Labels Γ} {e f : Env Γ} {s : Label Γ a}

theorem weak_right (Γ : Ctx) : Weak (@right Δ Γ) := by
  induction Γ with
  | nil => exact weak_id
  | cons a Γ ih => exact ih.comp (weak_shift (a := a))

theorem weak_value (t : Tm Γ a) (ρ : Ren Γ Δ) (p : Weak ρ) :
    value false (names false) (ren ρ t) = value false (names false) t := by
  rw [value_ren]
  congr 1
  funext _ j
  simp only [names,p j]

/-- Keep the functional inputs and turn all ground inputs into
distinct new variables, even when the input terms shared names. -/
def abstractGround (p : Trial Γ) : Trial Γ :=
  ⟨(show Sub Γ (Γ ++ p.ctx) from fun {a} x => match a with
    | .atom _ => .var (left p.ctx x)
    | _ ⇒ _ => ren (right Γ) (p.give x))⟩

def AgreeFn (e f : Env Γ) := ∀ {a b} (x : Var Γ (a ⇒ b)), e x = f x

theorem saved (p : Trial Γ) : AgreeFn (onTrial (abstractGround p)) (onTrial p) :=
  fun x => weak_value (p.give x) _ (weak_right Γ)

theorem check_agree (h : AgreeFn e f) (x : Var Γ a) (v : Check f s (f x)) :
    Check e s (e x) := by
  cases s with
  | low | rigid => trivial
  | @bank i m g =>
    obtain ⟨Δ,t,u,w⟩ := v
    refine ⟨Δ,t,(h x).trans u,?_⟩
    have eq : loadG e g = loadG f g := by
      funext s
      exact congrArg (gate (i := i) (m := m+1)) (h (g s))
    exact eq.trans (w.trans (congrArg (fun a => gates (host (i := i) (m := m+1) a)) (h x).symm))

theorem Inputs.agree (p : Inputs B 0 e) (q : Trial Γ) (h : AgreeFn (onTrial q) e) :
    Inputs B 0 (onTrial q) :=
  ⟨fun _ => trusted_names _ _ _,fun _ => twins _ false,
    fun x => check_agree h x (p.spec x)⟩

theorem valid_formal {p : Trial Γ} (h : Inputs B 0 (onTrial p)) :
    Inputs B 0 (onTrial (abstractGround p)) := h.agree _ (saved p)

def combine {D : Nat → Type} :
    {Γ : Ctx} → Assignment D Γ → Assignment D Δ → Assignment D (Γ ++ Δ)
  | [], _, d => d
  | _ :: _, e, d => fun x => match x with
    | .vz => e .vz
    | .vs i => combine (fun j => e (.vs j)) d i

theorem at_left {D : Nat → Type} (e : Assignment D Γ) (d : Assignment D Δ) (j : Var Γ a) :
    combine e d (left Δ j) = e j := by
  induction j with
  | vz => rfl
  | vs j ih => exact ih (fun k => e (.vs k))

theorem at_right {D : Nat → Type} (e : Assignment D Γ) (d : Assignment D Δ) (j : Var Δ a) :
    combine e d (right Γ j) = d j := by
  induction Γ with
  | nil => rfl
  | cons _ Γ ih => exact ih (fun k => e (.vs k))

end Matching.StretchOps
