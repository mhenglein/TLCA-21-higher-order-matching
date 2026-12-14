import AdvBranchBody

/-! How much one test can see, for an arbitrary supply at each position.
No assumption that the supply consists of the two intended bits. -/
namespace Matching.Adversary.Branch

open Trim Hidden Powers

variable {n : Nat} {Δ Γ : Ctx} {a : Ty}

theorem head_fails (σ : Sub (Scope (n+1)) []) (h : test σ (guards (n+1)))
    (u : Path (n+1)) (f : ¬ test σ (flow u true)) :
    ¬ test (drop σ) (flow (tail u) true) := by
  intro e
  apply f
  rw [test,flow_succ]
  exact (Conv.app (.refl _) e).trans (starts _ ((guards_succ _).mp h).1 _)

theorem one_flow (σ : Sub (Scope n) []) (h : test σ (guards n))
    (u v : Path n) (a : ¬ test σ (flow u true)) (b : ¬ test σ (flow v true)) : u = v := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨p,q⟩ := (guards_succ _).mp h
    obtain ⟨d,r⟩ := resets _ p
    have k (t : Path (n+1)) (l : ¬ test σ (flow t true)) : t 0 ≠ d := by
      intro e
      apply l
      rw [test,flow_succ,e]
      exact r _ (running _ q _ _)
    have bin : ∀ i j z : Bool, i ≠ z → j ≠ z → i = j := by decide
    have first := bin _ _ d (k u a) (k v b)
    have last := ih _ q _ _ (head_fails _ h u a) (head_fails _ h v b)
    funext j
    cases j using Fin.cases with
    | zero => exact first
    | succ j => exact congrFun last j

/-- A closed substitution accepting the base can reject at most one change. -/
theorem at_most_one (σ : Sub (Scope n) []) (h : test σ (base n))
    (u v : Path n) (a : ¬ test σ (change u)) (b : ¬ test σ (change v)) : u = v := by
  have p := (base_iff _).mp h
  exact one_flow _ p u v (fun l => a ((body_iff _ _ _).mpr ⟨p,l⟩))
    (fun l => b ((body_iff _ _ _).mpr ⟨p,l⟩))

theorem canonical (u v : Path n) : test (supply u empty) (change v) ↔ u ≠ v := by
  constructor
  · intro h e
    subst v
    exact reject _ h
  · intro e
    apply Classical.byContradiction
    exact fun h => e (at_most_one _ (standard _) _ _ (reject _) h)

theorem flow_tracks (σ : Sub (Scope n) Δ) (u v : Path n) (s t : Bool) :
    Cellular.Tracks (sub σ (flow u s)) (sub σ (flow v t)) := by
  induction n with
  | zero => rw [flow_zero,flow_zero]; exact scale_tracks _ _
  | succ n ih =>
    rw [flow_succ,flow_succ]
    exact apply_tracks (apply_tracks (gate_tracks _ _) (same _)) (ih _ _ _)

theorem variants (σ : Sub (Scope n) Δ) (u : Path n) :
    Cellular.Tracks (sub σ (base n)) (sub σ (change u)) :=
  apply_tracks (same _) (flow_tracks σ _ _ _ _)

/-- Even a context using the body any number of times cannot reject
a change at a terminal result. The supply itself can be open. -/
theorem leaves (σ : Sub (Scope n) Δ) (τ : Sub Γ Δ) (v : Tm (C :: Γ) a) (u : Path n)
    (h : Cellular.terminal (nf (sub (push (sub σ (base n)) τ) v)) = true) :
    Conv (sub (push (sub σ (base n)) τ) v) (sub (push (sub σ (change u)) τ) v) := by
  refine conv_iff.mpr (Cellular.observed _ _ (Cellular.better_term ?_ v) h)
  intro _ i
  cases i with
  | vz => exact variants σ u
  | vs i => exact same _

end Matching.Adversary.Branch
