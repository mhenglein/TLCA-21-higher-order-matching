import CompleteHeadProject
import Neutral

namespace Matching.CompleteHead
open Visibility

variable {Γ : Ctx} {a : Ty} {r : Kinds Γ} {e : Envs Γ} {q : Bool} {P : Problem}

def verify : {Γ : Ctx} → {a : Ty} → Kinds Γ → Bool → Tm Γ a → Bool
  | _, _, _, _, .var _ | _, _, _, _, .con _ => true
  | _, _, r, q, .lam t => verify (moreKinds r q) q t
  | _, _, r, _, .app f t =>
    verify r false f && verify r (neutral (kind r f)) t && test r t (slot (kind r f))

def Output (r : Kinds Γ) (e : Envs Γ) (q : Bool) (t : Tm Γ a) :=
  Requested q a (Interpreted t e) ∧ (q = false → Projects r t e)

def Input (r : Kinds Γ) (e : Envs Γ) (t : Tm Γ a) :=
  Grant (kind r t) (Interpreted t e) ∧ Projects r t e

theorem checked {t : Tm Γ a} (h : verify r q t = true) (z : Given r e) :
    (Long t → Output r e q t) ∧ (Head t → Input r e t) := by
  induction t generalizing q with
  | var x =>
    refine ⟨?_,fun _ => ⟨z x,project_var x z⟩⟩
    intro l
    cases l
    exact ⟨grant_base (z x) _,fun _ => project_var x z⟩
  | @con Γ a i =>
    have p : Projects r (.con i : Tm Γ a) e :=
      fun _ _ _ _ _ n _ _ => exception (bare_const _ i) n _
    refine ⟨?_,fun _ => ⟨bare_const _ i,p⟩⟩
    intro l
    cases l
    exact ⟨grant_base (k := .rigid) (bare_const _ _) _,fun _ => p⟩
  | lam _ ih =>
    refine ⟨?_,by intro v; cases v⟩
    intro l
    cases l with
    | lam v =>
      refine ⟨request_lam (fun _ g => ((ih h (given_more z g)).1 v).1),?_⟩
      intro eq
      subst q
      exact project_lam fun x g =>
        ((ih h (given_more (q := false) (v := x) z g)).1 v).2 rfl
  | app f t ih iu =>
    simp only [verify,Bool.and_eq_true] at h
    have step (g : Head (.app f t)) : Input r e (.app f t) := by
      cases g with
      | app hf ht =>
        obtain ⟨v,p⟩ := (ih h.1.1 z).2 hf
        obtain ⟨u,s⟩ := (iu h.1.2 z).1 ht
        exact ⟨grant_app _ v u s h.2,project_app v p u s⟩
    refine ⟨?_,step⟩
    intro l
    cases l with
    | base g => exact ⟨grant_base (step g).1 q,fun _ => (step g).2⟩

def initial (ps : Plans Γ) : Kinds Γ := fun i => .unknown (ps i)

def inspect (P : Problem) (ps : Plans P.unknowns) :=
  verify (initial ps) true (Exposure.normal P.lhs)

theorem guarded {ps : Plans P.unknowns} (h : inspect P ps = true) : Guarded P ps := by
  intro e g
  obtain ⟨c,l⟩ := Exposure.correct P.lhs
  have ok : Given (initial ps) e := fun i => g i
  have w := ((checked h ok).1 l).1
  have eq : Interpreted P.lhs e = Interpreted (Exposure.normal P.lhs) e :=
    funext fun j => c.semantic rigid (e j)
  rw [eq]
  exact w

end Matching.CompleteHead
