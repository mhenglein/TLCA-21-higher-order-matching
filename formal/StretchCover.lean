import StretchSample

namespace Matching.StretchOps

open Callback
open TraceCut (Trial)
open Ground (higher)

variable {Γ Δ : Ctx} {a b : Ty} {i : Nat} {F : Frame} {p : Trial Γ} {B : Labels Γ}
  {t u : Tm Γ (O i)}

def shiftTrial (p : Trial Γ) (ρ : Ren p.ctx Δ) : Trial Γ :=
  ⟨fun x => ren ρ (p.give x)⟩

theorem shifted (p : Trial Γ) (ρ : Ren p.ctx Δ) (h : Weak ρ) :
    @onTrial _ (shiftTrial p ρ) = @onTrial _ p := by
  funext _ x
  exact weak_value _ _ h

theorem den_shift (p : Trial Γ) (ρ : Ren p.ctx Δ) (h : Weak ρ) (F : Frame) (t : Tm Γ a) :
    F.denote (sub (shiftTrial p ρ).give t) = F.denote (sub p.give t) := by
  have q := Positive.kept F (sub p.give t) ρ h
  rw [ren_sub] at q
  exact q

theorem ground_keep (h : ∀ p : Trial Γ, Inputs B 0 (onTrial p) → Succeeds F t p →
    F.denote (sub p.give t) = F.denote (sub p.give u)) : Keep F B t u := by
  intro p ok Δ ρ k c l
  have z : Inputs B 0 (onTrial (shiftTrial p ρ)) := by rw [shifted _ _ k]; exact ok
  have v : Succeeds F t (shiftTrial p ρ) := by
    refine ⟨c,?_⟩
    unfold Frame.observe
    rw [den_shift p ρ k]
    exact l
  have e := h _ z v
  rw [den_shift _ _ k,den_shift _ _ k] at e
  rw [e] at l
  exact l

def localBill (F : Frame) (Γ : Ctx) :=
  (F.environments (higher Γ)).rows.length * peak (F.pool.map costOf)

theorem formal_bill (ps : List (Trial Γ)) (t : Tm Γ (O i)) :
    bill (ps.map abstractGround) t ≤ bill ps t := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    rw [List.map_cons,bill,List.map_cons,List.sum_cons,bill,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (lighter _ _) ih

/-- A representative needs only one successful specialization.
Every ground argument is kept formal in its actual trial. -/
theorem sample (F : Frame) (B : Labels Γ) (t : Tm Γ (O i)) :
    ∃ ps : List (Trial Γ), bill ps t ≤ localBill F Γ ∧
      (∀ p ∈ ps, Inputs B 0 (onTrial p)) ∧
      ∀ u, Matches ps t u → Keep F B t u := by
  let R (k : Assignment F.Base (higher Γ)) (p : Trial Γ) :=
    @key _ F p = @k ∧ Inputs B 0 (onTrial p) ∧ Succeeds F t p
  obtain ⟨ps,d,g,w⟩ := Positive.sample (F.environments (higher Γ)).rows R
  refine ⟨ps.map abstractGround,?_,?_,?_⟩
  · have ok (p : Trial Γ) (m : p ∈ ps) := (g p m).choose_spec.2.2.in_pool
    exact Nat.le_trans (formal_bill ps t)
      (Nat.le_trans (bill_le ok) (Nat.mul_le_mul_right _ d))
  · intro q m
    obtain ⟨p,j,rfl⟩ := List.mem_map.mp m
    exact valid_formal (g p j).choose_spec.2.1
  · intro u h
    apply ground_keep
    intro q v s
    obtain ⟨p,j,z,_⟩ := w (key F q) (Table.covers _ _) ⟨q,rfl,v,s⟩
    exact restore z (h _ (List.mem_map_of_mem j))

end Matching.StretchOps
