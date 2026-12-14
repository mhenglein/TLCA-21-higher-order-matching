import StretchSpread

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility
open Live (refs narrow width)
open TraceCut (Fits)

variable {Γ Δ : Ctx} {a b : Ty} {n i r : Nat} {σ : Sub Γ Δ}

/-- Replacing a unary variable by the diagonal of a nonnullary
operation preserves the width of a long term. -/
theorem spread (t : Tm Γ a) (p : Along σ) (s : narrow n t = true) :
    (Long t → ∃ u, Conv (sub σ t) u ∧ Fits n u ∧ refs u ⊆ refs t) ∧
    (Head t → ∃ u, Conv (sub σ t) u ∧ Front n t u) := by
  induction t generalizing Δ with
  | var x =>
    have g := (p.2 x).base x rfl s
    refine ⟨?_,fun _ => ⟨_,.refl _,g⟩⟩
    intro h; cases h
    exact ⟨_,.refl _,g.base⟩
  | con j =>
    refine ⟨?_,fun _ => ⟨_,.refl _,.head (.con _) rfl (by simp [sub,refs])⟩⟩
    intro h; cases h
    exact ⟨_,.refl _,⟨.base (.con _),rfl⟩,by simp [sub,refs]⟩
  | lam t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro h
    cases h with
    | lam l =>
      obtain ⟨u,e,v,g⟩ := (ih p.more ((Bool.and_eq_true _ _).mp s).2).1 l
      have sub := lambda_refs p.1 g
      exact ⟨.lam u,.lam e,⟨.lam v.1,(Bool.and_eq_true _ _).mpr
        ⟨decide_eq_true (Nat.le_trans (narrower sub) (Live.root s)),v.2⟩⟩,sub⟩
  | app f t ih iu =>
    have part : Head (.app f t) → ∃ u, Conv (sub σ (.app f t)) u ∧ Front n (.app f t) u := by
      intro h
      cases h with
      | app k l =>
        obtain ⟨s₁,s₂⟩ := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp s).2
        obtain ⟨v,e,g⟩ := (ih p s₁).2 k
        obtain ⟨u,q,w,z⟩ := (iu p s₂).1 l
        obtain ⟨r,m,o⟩ := g.step w z s
        exact ⟨_,(Conv.app e q).trans m,o⟩
    refine ⟨?_,part⟩
    intro h
    cases h with
    | base l =>
      obtain ⟨v,e,g⟩ := part l
      exact ⟨v,e,g.base⟩

def diagonals (i r : Nat) (Γ : Ctx) : Sub (D i :: Γ) (G i (r+1) :: Γ) :=
  push (diagonal .vz) (fun x => .var (.vs x))

theorem diagonals_ok (i r : Nat) (Γ : Ctx) : Along (diagonals i r Γ) := by
  refine ⟨rfl,?_⟩
  intro _ x
  cases x with
  | vz => exact .diag .vz
  | vs j => exact .var (.vs j)

end Matching.StretchOps
