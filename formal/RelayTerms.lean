import RelayMeasure

/-! Open the leading lambdas on actual syntactic arguments.
No bound on their size, types of free variables or reentry is used. -/
namespace Matching.Relay

open Profile (Scheme Labels Keeps prepare trim)
open Visibility (prune layer heads Roles)
open Positive (Args fill Probe ask)

variable {Γ Δ : Ctx} {a b : Ty}

theorem congr_args (s : Args Γ a) {t u : Tm Γ a} (h : Conv t u) :
    Conv (fill s t) (fill s u) := by
  induction s with
  | stop => exact h
  | more u s ih => exact ih (.app h (.refl _))

theorem open_arg (σ : Sub Γ Δ) (v : Tm Δ a) (s : Args Δ b) (t : Tm (a :: Γ) b) :
    Conv (fill (.more v s) (sub σ (.lam t))) (fill (a := b) s (sub (push v σ) t)) := by
  apply congr_args s
  refine (Conv.beta (sub (slift σ) t) v).trans ?_
  rw [sub_sub]
  have eq : (fun b (x : Var (a :: Γ) b) => sub (single v) (slift σ x)) = @push _ _ _ v σ := by
    funext _ x
    cases x with
    | vz => rfl
    | vs j => rw [slift,sub_ren]; exact sub_id _
  rw [eq]
  exact .refl _

def Prefix : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, .atom _, _ => True
  | _, _ ⇒ _, .lam t => Prefix t
  | _, _ ⇒ _, _ => False

theorem retains_prefix (t : Tm Γ a) (l : Long t) (r : Roles Γ) (k : Nat) :
    Prefix (prune (some k) r false 0 t).1 := by
  induction a generalizing Γ with
  | atom => rw [Prefix]; trivial
  | arr a b _ ih =>
    cases l with
    | lam lt => exact ih _ lt _

theorem trial (t : Tm Γ a) (l : Prefix t) (A : Scheme) (p : Labels Γ)
    (σ : Sub Γ Δ) (s : Args Δ a) :
    ∃ L : List Nat, L.length < 2 * heads (nf (fill s (sub σ t))) ∧
      ∀ m, Keeps m L → Conv (fill s (sub σ t)) (fill s (sub σ (prepare A m p t))) := by
  induction a generalizing Γ with
  | atom i =>
    cases s
    have eq (m : Profile.Mask) : prepare A m p t = Profile.change m p 0 t :=
      by cases t <;> rfl
    simp only [eq]
    exact ground p σ t
  | arr a b _ ih =>
    cases s with
    | more v s =>
      cases t with
      | var | con | app => cases l
      | lam t =>
        obtain ⟨L,z,q⟩ := ih t l (Profile.add p (A a)) (push v σ) s
        have f := open_arg σ v s t
        refine ⟨L,by rw [conv_iff.mp f]; exact z,?_⟩
        intro m h
        exact f.trans ((q m h).trans (open_arg σ v s _).symm)

theorem probe_support (A : Scheme) (t : Tm [] a) (l : Prefix t) (p : Probe a) :
    ∃ L : List Nat, L.length < 2 * heads (nf (ask p t)) ∧
      ∀ m, Keeps m L → Conv (ask p t) (ask p (Profile.trim A m t)) := by
  have e (u : Tm [] a) : sub (fun j => .var (Positive.top (Γ := p.ctx) j)) u =
      ren Positive.top u :=
    (sub_ren u Positive.top vars).symm.trans (sub_id _)
  have h := trial t l A Profile.initial (fun j => .var (Positive.top j)) p.args
  simp only [e] at h
  exact h

end Matching.Relay
