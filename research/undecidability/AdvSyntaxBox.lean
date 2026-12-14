import AdvSyntaxTest

/-! Curried finite products of inputs, and the term for the wrapper. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}

abbrev Inputs (d : Nat) (Γ : Ctx) := Fin d → Tm Γ C
abbrev Body (d : Nat) (Γ : Ctx) :=
  ∀ {Δ : Ctx}, Ren Γ Δ → Inputs d Δ → Tm Δ C

def supply : {d : Nat} → Tm Γ (Box d) → Inputs d Γ → Tm Γ C
  | 0, h, _ => h
  | _+1, h, x => supply (.app h (x 0)) (fun i => x i.succ)

def pack : {d : Nat} → {Γ : Ctx} → Body d Γ → Tm Γ (Box d)
  | 0, _, f => f (fun j => j) Fin.elim0
  | k+1, _, f => .lam (pack (d := k)
      (fun ρ x => f (fun j => ρ (.vs j)) (Fin.cases (.var (ρ .vz)) x)))

def guardTm (t : Tm Γ (Box d)) : Tm Γ (Box d) :=
  pack (fun ρ x => marksTm x (.app cleanTm (supply (ren ρ t) x)))

theorem eval_supply (e : Assignment Counts Γ) (h : Tm Γ (Box d)) (x : Inputs d Γ) :
    eval dark e (supply h x) = offer (eval dark e h) (fun i => eval dark e (x i)) := by
  induction d with
  | zero => rfl
  | succ k ih => exact ih (.app h (x 0)) (fun i => x i.succ)

def Covers (e : Assignment Counts Γ) (ρ : Ren Γ Δ) (v : Assignment Counts Δ) :=
  ∀ {a} (i : Var Γ a), v (ρ i) = e i

theorem eval_along {e : Assignment Counts Γ} {ρ : Ren Γ Δ} {v : Assignment Counts Δ}
    (h : Covers e ρ v) (t : Tm Γ a) : eval dark v (ren ρ t) = eval dark e t := by
  rw [eval_ren]
  congr 1
  funext _ i
  exact h i

theorem eval_pack (e : Assignment Counts Γ) (f : Body d Γ) (v : VectorC d → Model C)
    (h : ∀ {Δ} (ρ : Ren Γ Δ) (x : Inputs d Δ) (u : Assignment Counts Δ), Covers e ρ u →
      eval dark u (f ρ x) = v (fun i => eval dark u (x i))) :
    eval dark e (pack f) = Probe.curry d v := by
  induction d generalizing Γ with
  | zero =>
    apply (h (fun i => i) Fin.elim0 e (fun _ => rfl)).trans
    exact congrArg v (funext fun i => i.elim0)
  | succ k ih =>
    funext y
    refine ih (extend (a := C) y e)
      (fun ρ x => f (fun j => ρ (.vs j)) (Fin.cases (.var (ρ .vz)) x))
      (fun z => v (Fin.cases y z)) ?_
    intro Δ ρ x u a
    apply (h (fun j => ρ (.vs j)) (Fin.cases (.var (ρ .vz)) x)
      u (fun i => a (.vs i))).trans
    apply congrArg v
    funext i
    cases i using Fin.cases with
    | zero => exact a .vz
    | succ => rfl

theorem eval_guard (e : Assignment Counts Γ) (t : Tm Γ (Box d)) :
    eval dark e (guardTm t) = guardBox (eval dark e t) := by
  unfold guardTm guardBox
  apply eval_pack
  intro Δ ρ x v h
  rw [eval_marks,eval_clean,eval_supply,eval_along h]

theorem guard_closed {v : Model (Box d)} (h : closed (Box d) v) :
    closed (Box d) (guardBox v) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨guardTm t,eval_guard _ _⟩

end Matching.Adversary.Arena.Code
