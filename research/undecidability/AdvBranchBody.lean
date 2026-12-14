import AdvBranchPort

/-! A successful body and a family of alternatives in the same
cellular class. Each alternative fails on one canonical path. -/
namespace Matching.Adversary.Branch

open Trim Hidden Powers

abbrev Path (n : Nat) := Fin n → Bool
abbrev Scope (n : Nat) := inputs n []

variable {Δ : Ctx} {n : Nat}

def tail (u : Path (n+1)) : Path n := fun j => u j.succ
def drop (σ : Sub (Scope (n+1)) Δ) : Sub (Scope n) Δ := fun j => σ (.vs j)

def guards : (n : Nat) → Tm (Scope n) C
  | 0 => one
  | n+1 => join (probe (.var .vz)) (ren shift (guards n))

def flow : {n : Nat} → Path n → Bool → Tm (Scope n) C
  | 0, _, s => scale s
  | n+1, u, s => .app (port (.var .vz) (u 0))
      (ren shift (flow (n := n) (tail u) s))

def body (u : Path n) (s : Bool) : Tm (Scope n) C := join (guards n) (flow u s)

def base (n : Nat) : Tm (Scope n) C := body (fun _ => true) false

def change (u : Path n) : Tm (Scope n) C := body u true

def test (σ : Sub (Scope n) []) (t : Tm (Scope n) C) := Conv (sub σ t) one

theorem flow_zero (σ : Sub (Scope 0) Δ) (u : Path 0) (s : Bool) :
    sub σ (flow u s) = scale s := by cases s <;> rfl

theorem flow_succ (σ : Sub (Scope (n+1)) Δ) (u : Path (n+1)) (s : Bool) :
    sub σ (flow u s) = .app (port (σ .vz) (u 0)) (sub (drop σ) (flow (tail u) s)) := by
  erw [flow,sub,sub_ren]
  cases u 0 <;> rfl

theorem guards_succ (σ : Sub (Scope (n+1)) []) :
    test σ (guards (n+1)) ↔ valid (σ .vz) ∧ test (drop σ) (guards n) := by
  unfold test
  erw [guards,join,sub,sub_ren]
  exact join_one _ _

theorem body_iff (σ : Sub (Scope n) []) (u : Path n) (s : Bool) :
    test σ (body u s) ↔ test σ (guards n) ∧ test σ (flow u s) := join_one _ _

theorem running (σ : Sub (Scope n) []) (h : test σ (guards n)) (u : Path n) (s : Bool) :
    positiveC (sub σ (flow u s)) := by
  induction n with
  | zero =>
    rw [flow_zero]
    cases s
    · exact ⟨0,.refl _⟩
    · exact ⟨1,.refl _⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := (guards_succ _).mp h
    rw [flow_succ]
    exact preserves _ (starts _ a _) _ (ih _ b _)

theorem safe (σ : Sub (Scope n) []) (h : test σ (guards n)) (u : Path n) :
    test σ (flow u false) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    obtain ⟨a,b⟩ := (guards_succ _).mp h
    rw [test,flow_succ]
    exact (Conv.app (.refl _) (ih _ b _)).trans (starts _ a _)

theorem base_iff (σ : Sub (Scope n) []) : test σ (base n) ↔ test σ (guards n) := by
  rw [base,body_iff]
  exact ⟨And.left,fun h => ⟨h,safe _ h _⟩⟩

theorem standard (u : Path n) : test (supply u empty) (base n) := by
  rw [base_iff]
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [guards_succ]
    exact ⟨bit_valid (u 0),ih (tail u)⟩

theorem double (u : Path n) : Conv (sub (supply u empty) (flow u true)) (two (Γ := [])) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [flow_succ]
    exact (Conv.app (.refl _) (ih (tail u))).trans (passes _)

theorem reject (u : Path n) : ¬ test (supply u empty) (change u) := by
  intro h
  have r := ((body_iff _ _ _).mp h).2
  cases ((double u).symm.trans r).same_nf

end Matching.Adversary.Branch
