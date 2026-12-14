import StretchSetup

namespace Matching.StretchOps

open Callback
open TraceCut (Trial)

def Supplies (σ : Sub Γ Δ) (y : Tm Δ (H i m)) (g : Panel Γ i m) :=
  ∀ s (e : Env Δ), gate (i := i) (m := m) (value false e (σ (g s))) =
    gates (host (value false e y)) s

variable {Γ Δ Θ : Ctx} {a : Ty} {F : Frame} {A : Sig} {M i m : Nat}
  {σ : Sub Γ Δ} {t : Tm Δ (H i (m+1))} {g : Panel Γ i (m+1)}

theorem signal_order (i r m : Nat) : (Signal i r m).order ≤ 4 := by
  have w : (G i r).order ≤ 2 := by
    induction r with
    | zero => exact Nat.le_succ _
    | succ r ih => exact Nat.max_le.mpr ⟨Nat.le_refl _,ih⟩
  have u : (Multi i r).order ≤ 3 := Nat.max_le.mpr ⟨Nat.succ_le_succ w,Nat.le_add_right 1 2⟩
  induction m with
  | zero => exact Nat.le_add_right 1 3
  | succ m ih => exact Nat.max_le.mpr ⟨Nat.succ_le_succ u,ih⟩

theorem Supplies.test (h : Supplies σ t g) (p : Trial Δ) :
    loadG (onTrial (expand σ p)) g =
      gates (host (i := i) (m := m+1) (value false (names false) (sub p.give t))) := by
  funext s
  have z : value false (names false) (sub p.give (σ (g s))) = value false (onTrial p) (σ (g s)) :=
    value_sub _ _ _
  rw [value_sub]
  exact (congrArg (gate (i := i) (m := m+1)) z).trans (h s (onTrial p))

theorem Setup.bank (h : Setup F M A σ) (u : Plug t) (v : Supplies σ t g)
    (l : Scale F M (H i (m+1))) : Setup F M A (push t σ) := by
  obtain ⟨z,w,q⟩ := h
  refine ⟨z.add u,⟨stackL w.labels (.bank (fun s => .vs (g s))),nextPlan w.plan _,
    extend (high w.rates g) w.rates,w.types.enter l,w.fees.addHigh g,Prepared.more w.prepared _,
    w.price.more (high_valid w.price.1 g)⟩,?_⟩
  intro p
  rw [extend_trial,grow_constant]
  refine ⟨(q p).1.push (trusted_names _ _ _) (twins _ false)
    ⟨p.ctx,sub p.give t,rfl,Supplies.test v p⟩,?_⟩
  apply Permit.enter (q p).2
  intro n
  simp only [Option.map_none,Option.getD_none,ite_self]
  exact ⟨signal_order i 1 _,bare_input _⟩

end Matching.StretchOps
