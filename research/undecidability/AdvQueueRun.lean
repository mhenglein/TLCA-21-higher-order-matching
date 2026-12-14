import AdvQueueMachine

/-! The finite controller and the three-colour order game have a
common plan exactly when the queue machine has an accepting run. -/
namespace Matching.Adversary.Queue

open Colours (Pattern)

variable {m n : Nat} (M : Machine m) {s : Fin m} {q : List Bool}

theorem sound (w : Plan n) (u : Pattern n) (r : Stored u q)
    (a : ordered w q.length) (d : wins (dataGame M) w s u) : Runs M s q := by
  induction w generalizing s q with
  | stop =>
    have h := (ordered_stop _ r.bound).mp a
    obtain rfl := List.length_eq_zero_iff.mp h
    exact .stop d
  | write b w ih =>
    apply Runs.put b
    apply ih _ (r.push b) _ ((data_write _ _ _ _).mp d)
    simpa using (ordered_write _ _ _).mp a
  | read j w ih =>
    obtain ⟨h,o⟩ := (ordered_read _ _ _ r.bound).mp a
    cases q with
    | nil => cases h
    | cons b q =>
      have e := Nat.succ.inj h
      have l := (data_read _ _ _ _).mp d
      rw [r.first j e] at l
      rw [e] at o
      exact .get (ih u r.pop o l)

theorem completePlan (run : Runs M s q) (u : Pattern n) (r : Stored u q) :
    ∃ w, ordered w q.length ∧ wins (dataGame M) w s u := by
  induction run generalizing n with
  | stop k => exact ⟨.stop,(ordered_stop _ r.bound).mpr rfl,k⟩
  | put b _ ih =>
    obtain ⟨w,h,d⟩ := ih _ (r.push b)
    exact ⟨.write b w,(ordered_write _ _ _).mpr (by simpa using h),(data_write _ _ _ _).mpr d⟩
  | @get s q b _ ih =>
    let j : Fin n := ⟨q.length,r.bound⟩
    obtain ⟨w,h,d⟩ := ih u r.pop
    refine ⟨.read j w,(ordered_read _ _ _ r.bound).mpr ⟨rfl,h⟩,(data_read _ _ _ _).mpr ?_⟩
    rw [r.first j rfl]
    exact d

theorem commonPlan : acceptsQueue M ↔ ∃ w, won fifo w ∧ won (dataGame M) w := by
  have r : Stored (n := 0) Fin.elim0 [] := ⟨Nat.zero_le _,fun i => Fin.elim0 i⟩
  constructor
  · intro a
    obtain ⟨w,h,d⟩ := completePlan M a _ r
    exact ⟨w,(ordered_empty _).mp h,d⟩
  · rintro ⟨w,h,d⟩
    exact sound M w _ r ((ordered_empty _).mpr h) d

end Matching.Adversary.Queue
