import StretchMasks

namespace Matching.StretchOps

open Callback
open TraceCut (Trial)
open CompleteHead (zero cmp_zero)

def Setup (F : Frame) (M : Nat) (A : Sig) (σ : Sub Γ Δ) :=
  Plugs σ ∧ ∃ w : Scheme F M A Γ, ∀ p : Trial Δ,
    Inputs w.labels 0 (onTrial (expand σ p)) ∧ Permit w.labels w.plan (Constant (expand σ p))

variable {Γ Δ Θ : Ctx} {a b : Ty} {F : Frame} {A : Sig} {M i m : Nat}
  {σ : Sub Γ Δ} {t : Tm Δ a}

theorem Setup.initial (F : Frame) (M : Nat) (A : Sig) : Setup F M A (empty : Sub [] []) := by
  let B : Labels [] := fun x => nomatch x
  let R : Plan [] := fun x => nomatch x
  let r : CompleteHead.Rates [] := fun x => nomatch x
  refine ⟨(by intro _ x; cases x),⟨B,R,r,?_,?_,?_,?_⟩,?_⟩
  · intro _ x; cases x
  · constructor <;> intro _ x <;> cases x
  · intro _ x; cases x
  · constructor <;> intro _ x <;> cases x
  · intro p
    refine ⟨?_,by intro _ x; cases x⟩
    constructor <;> intro _ x <;> cases x

theorem Setup.renamed (h : Setup F M A σ) (ρ : Ren Δ Θ) :
    Setup F M A (fun j => ren ρ (σ j)) := by
  obtain ⟨v,w,q⟩ := h
  refine ⟨fun j => Plug.renamed (v j) ρ,w,?_⟩
  intro p
  let t : Trial Δ := ⟨fun x => p.give (ρ x)⟩
  have e : expand (fun x => ren ρ (σ x)) p = expand σ t := by
    unfold expand
    congr 1
    funext _ x
    exact sub_ren _ _ _
  rw [e]
  exact q _

theorem Plugs.add (h : Plugs σ) (u : Plug t) : Plugs (push t σ) := by
  intro b x
  cases x with
  | vz => exact u
  | vs x => exact h x

theorem grow_constant (σ : Sub Γ Δ) (t : Tm Δ a) (p : Trial Δ) :
    Constant (expand (push t σ) p) =
      extendE (Constant (expand σ p)) (a := a) (fun _ => eval rigid reflectVars (sub p.give t)) := by
  funext _ _ j
  cases j <;> rfl

theorem bare_input (t : Tm Δ a) :
    Visibility.Safe a (fun _ => eval rigid reflectVars t) :=
  Visibility.safe_term t (fun _ => reflectVars) (fun j =>
    (Visibility.safe_reads_bare _).2 _ (Visibility.bare_var _ j.level))

theorem Setup.low (h : Setup F M A σ) (p : Plug t) (l : a.order ≤ 3)
    (v : Scale F M a) : Setup F M A (push t σ) := by
  obtain ⟨g,w,q⟩ := h
  refine ⟨g.add p,⟨stackL w.labels (.low l),nextPlan w.plan a,extend (zero a) w.rates,
    w.types.enter v,w.fees.enter (cmp_zero _) trivial,Prepared.more w.prepared _,w.price.more (cmp_zero _)⟩,?_⟩
  intro u
  rw [extend_trial,grow_constant]
  refine ⟨(q u).1.push (trusted_names _ _ _) (twins _ false) trivial,?_⟩
  apply Permit.enter (q u).2
  intro n
  simp only [Option.map_none,Option.getD_none,ite_self]
  exact ⟨Nat.le_succ_of_le l,bare_input _⟩

end Matching.StretchOps
