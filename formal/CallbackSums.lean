import CallbackSlots

namespace Matching.Callback

open TraceCut (Trial)
open CompleteHead (Rates zero cmp_zero)

def expand (σ : Sub Γ Δ) (p : Trial Δ) : Trial Γ := ⟨fun j => sub p.give (σ j)⟩

def Setup (M : Nat) (σ : Sub Γ Δ) :=
  Inserts σ ∧ InRange M Γ ∧ ∃ B : Labels Γ, ∃ r : Rates Γ, Funded B r r ∧
    ∀ p : Trial Δ, Input B 0 (onTrial (expand σ p))

variable {Γ Δ Θ : Ctx} {M i m : Nat} {σ : Sub Γ Δ} {a : Ty}

theorem Setup.renamed (h : Setup M σ) (ρ : Ren Δ Θ) : Setup M (fun x => ren ρ (σ x)) := by
  obtain ⟨v,u,B,r,f,q⟩ := h
  refine ⟨fun x => (v x).renamed ρ,u,B,r,f,?_⟩
  intro p
  let t : Trial Δ := ⟨fun x => p.give (ρ x)⟩
  have e : expand (fun x => ren ρ (σ x)) p = expand σ t := by
    unfold expand
    congr 1
    funext _ x
    exact sub_ren _ _ _
  rw [e]
  exact q _

theorem extend_trial (σ : Sub Γ Δ) (t : Tm Δ a) (p : Trial Δ) :
    @onTrial _ (expand (push t σ) p) =
      @extendBy _ a (value false (names false) (sub p.give t)) (onTrial (expand σ p)) := by
  funext _ j
  cases j <;> rfl

theorem Setup.low (h : Setup M σ) {t : Tm Δ a} (p : Entry Δ t) (l : a.order ≤ 3)
    (v : Limited M a) : Setup M (push t σ) := by
  obtain ⟨g,c,B,r,f,q⟩ := h
  refine ⟨?_,range_cons c v,stackL B (.low l),extend (zero a) r,
    f.enter (cmp_zero _) trivial,?_⟩
  · intro _ j
    cases j with
    | vz => exact p
    | vs j => exact g j
  · intro u
    rw [extend_trial]
    exact (q u).enter (trusted_names _ _ _) (twins _ false) trivial

def Gives (σ : Sub Γ Δ) (y : Var Δ (H i m)) (g : Panel Γ i m) :=
  ∀ s (e : Env Δ), renders e y s (value false e (σ (g s)))

theorem assigned {y : Var Δ (H i m)} {g : Panel Γ i m} (w : Gives σ y g) (p : Trial Δ) :
    loadG (onTrial (expand σ p)) g = gates (host (onTrial p y)) := by
  funext s
  have z : value false (names false) (sub p.give (σ (g s))) = value false (onTrial p) (σ (g s)) :=
    value_sub _ _ _
  exact (congrArg (gate (i := i) (m := m)) z).trans (w s (onTrial p))

theorem Setup.bank (h : Setup M σ) {y : Var Δ (H i (m+1))} {g : Panel Γ i (m+1)}
    (w : Gives σ y g) (l : Limited M (H i (m+1))) :
    Setup M (push (.var y) σ) := by
  obtain ⟨v,c,B,r,f,q⟩ := h
  refine ⟨?_,range_cons c l,stackL B (.bank (fun s => .vs (g s))),extend (high r g) r,
    f.addHigh g,?_⟩
  · intro _ j
    cases j with
    | vz => exact .direct _
    | vs j => exact v j
  · intro p
    rw [extend_trial]
    exact (q p).enter (trusted_names _ _ _) (twins _ false)
      ⟨p.ctx,p.give y,rfl,assigned w p⟩

end Matching.Callback
