import TwinPower

namespace Matching.Twin

open Choice (Want)

theorem id_pow (n : Nat) (x : α) : pow id n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem const_pow (n : Nat) (x z : α) : pow (fun _ => z) (n+1) x = z := rfl

theorem composition (h : α → α) (x : α) (k u : Nat) :
    times h (fun p q => pow p k (pow q u x)) = pow h (k*u) x := by
  simp only [times,id_pow]
  cases u with
  | zero => rw [Nat.mul_zero]; rfl
  | succ u =>
    simp only [const_pow]
    exact pow_mul h _ _ _

theorem through (h : α → α) (f : (α → α) → (α → α) → α)
    (x : α) (k u : Nat) (s : ∀ p q, f p q = pow p k (pow q u x)) :
    times h f = pow h (k*u) x := by
  rw [show f = _ from funext (fun p => funext (s p)),composition]

theorem len (w : Word) : w.length = pl w + qr w := by
  induction w with
  | nil => rfl
  | cons j w ih => cases j <;> simp only [List.length_cons,pl,qr] <;> omega

theorem counts {n m : Nat} (h : n * m = 1) : n = 1 ∧ m = 1 := by
  cases n with
  | zero => rw [Nat.zero_mul] at h; cases h
  | succ n =>
    cases m with
    | zero => rw [Nat.mul_zero] at h; cases h
    | succ m =>
      rw [Nat.succ_mul,Nat.mul_succ] at h
      omega

theorem recover {w : Word} (a : pl w = 1) (b : front w * qr w = 1) :
    w = [true,false] := by
  obtain ⟨u,v⟩ := counts b
  cases w with
  | nil => cases a
  | cons j w =>
    cases j with
    | false => cases u
    | true =>
      have z := len w
      change pl w + 1 = 1 at a
      change qr w = 1 at v
      cases w with
      | nil => cases v
      | cons j w =>
        cases j
        · rw [List.length_cons] at z
          rw [List.eq_nil_of_length_eq_zero (show w.length = 0 by omega)]
        · change pl w + 1 + 1 = 1 at a
          omega

theorem zero_left (t : Tm [] Want) :
    (report t false).1 = (pow pushR (qr (report t false).1)
      (if (report t false).2 then goal else lost)).1 := by
  have h := expands t false id pushR goal
  change report t false = render id pushR goal (report t false) at h
  unfold render at h
  rw [pow_right] at h
  exact congrArg Prod.fst h

end Matching.Twin
