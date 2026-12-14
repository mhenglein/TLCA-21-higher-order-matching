import SideDecision
import StretchExamples
import TwinGroup

namespace Matching.Side

open Matching.Examples Counting

abbrev Blue := Ty.atom 1
abbrev Into := A ⇒ Blue
abbrev Back := Blue ⇒ A

def tower : Nat → Ty
  | 0 => H
  | n+1 => R ⇒ (tower n ⇒ Blue) ⇒ A

def ask (n : Nat) := tower n ⇒ Into ⇒ A ⇒ A

theorem tall (n : Nat) : (tower n).order = 2*n+4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change max 4 (max (max ((tower n).order+1) 1+1) 1) = _
    omega

theorem towers (n : Nat) : check true (tower n) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have c : guardTy (tower (n+1)) = true :=
      guard_eq.mpr (.inr ⟨Nat.le_refl _,rfl⟩)
    have d : guardTy ((tower n ⇒ Blue) ⇒ A) = true :=
      guard_eq.mpr (.inr ⟨Nat.zero_le _,rfl⟩)
    exact check_arr.mpr ⟨fun _ => guard_eq.mp c,rfl,
      check_arr.mpr ⟨fun _ => guard_eq.mp d,check_arr.mpr ⟨by simp,ih,rfl⟩,rfl⟩⟩

theorem arbitrary (n : Nat) : (ask n).order = 2*n+5 ∧ check false (ask n) = true := by
  constructor
  · change max ((tower n).order+1) 3 = _
    rw [tall]
    omega
  · exact check_arr.mpr ⟨by simp,towers n,rfl⟩

theorem growing (n : Nat) : guard (Recall.instanceAt n) = true ∧
    n+1 ≤ budget (Recall.instanceAt n) ∧ answer? (Recall.instanceAt n) = some true := by
  have h : guard (Recall.instanceAt n) = true := by
    refine (Bool.and_eq_true _ _).mpr ⟨rfl,List.all_eq_true.mpr ?_⟩
    intro x m
    have k := (Recall.fixed n _).mp m
    simp only [Recall.vocabulary,List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with (k|k|k|k|k|k) <;> cases k <;> rfl
  exact ⟨h,(Recall.exact_live n _).mp ((solve_iff h).mpr
    (Recall.unbounded n).1),retains (StretchOps.growing n).2.2⟩

theorem reentry : guard Demand.Reentry.problem = true ∧
    answer? Demand.Reentry.problem = some true := ⟨rfl,retains StretchOps.reentry.2⟩

theorem excluded :
    check false (StirlingBound.X StirlingBound.Z) = false ∧
    check false (StirlingBound.X StirlingBound.U) = false ∧
    guardTy Twin.J = false ∧ guard StretchOps.yes = false := ⟨rfl,rfl,rfl,rfl⟩

end Matching.Side
