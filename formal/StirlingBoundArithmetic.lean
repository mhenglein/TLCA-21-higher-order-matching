import StirlingBoundSizes

/-! The printed expression on p. 49, and the separate, larger expression
    that adds both kinds of allowances from pp. 49-50. -/
namespace Matching.StirlingBound

def lengthFactor (α : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => (α+1) ^ lengthFactor α (n+1)

def geom (α : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => geom α n + α^(n+1)

/-- The parameter S is the sum from 1 through g. Stirling's N is p*S. -/
def printedAt (g S p δ : Nat) := g * (p^2 * δ * (p*S) + p - 1)

def largerAt (g S p δ : Nat) :=
  g * max (δ + 2*p - 1) (p * (δ+p) * (p*S) + p - 1)

def printed (α n p δ : Nat) :=
  printedAt (lengthFactor α n) (geom α (lengthFactor α n)) p δ

def larger (α n p δ : Nat) :=
  largerAt (lengthFactor α n) (geom α (lengthFactor α n)) p δ

theorem printed_mono (g S δ : Nat) {p q : Nat} (h : p ≤ q) :
    printedAt g S p δ ≤ printedAt g S q δ :=
  Nat.mul_le_mul_left g (Nat.sub_le_sub_right
    (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right δ (Nat.pow_le_pow_left h 2))
      (Nat.mul_le_mul_right S h)) h) 1)

theorem larger_mono (g S δ : Nat) {p q : Nat} (h : p ≤ q) :
    largerAt g S p δ ≤ largerAt g S q δ := by
  apply Nat.mul_le_mul_left
  apply Nat.max_le.mpr
  constructor
  · apply Nat.le_trans _ (Nat.le_max_left _ _)
    omega
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    exact Nat.sub_le_sub_right (Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul h (Nat.add_le_add_left h δ))
        (Nat.mul_le_mul_right S h)) h) 1

theorem g_three : lengthFactor 7 3 = 2^24 := by decide

def eightPow (n : Nat) := 2^(3*n)

theorem next_seven (n k : Nat) (h : lengthFactor 7 (n+1) = k) :
    lengthFactor 7 (n+2) = eightPow k := by
  rw [lengthFactor, h, eightPow, Nat.pow_mul]

theorem g_four : lengthFactor 7 4 = eightPow (2^24) := next_seven 2 (2^24) g_three

theorem printed_zero (g S : Nat) : printedAt g S 2 0 = g := by
  simp [printedAt]

theorem printed_seven : printed 7 3 2 0 = 2^24 := (printed_zero _ _).trans g_three

theorem seven_small {p : Nat} (h : p ≤ 2) : printed 7 3 p 0 < 2^28 :=
  Nat.lt_of_le_of_lt (printed_mono _ _ _ h)
    (Nat.lt_of_le_of_lt (Nat.le_of_eq printed_seven) (by decide))

theorem no_exclusion_small : lengthFactor 7 3 * (0 + 2*2 - 1) < 2^28 := by
  rw [g_three]; decide

theorem geom_lt (g : Nat) : 2*geom 7 g < 7^(g+1) := by
  induction g with
  | zero => decide
  | succ g ih =>
    rw [geom, Nat.pow_succ 7 (g+1)]
    omega

theorem geom_pos (g : Nat) (h : 0 < g) : 0 < geom 7 g := by
  cases g with
  | zero => omega
  | succ g =>
    rw [geom]
    exact Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (Nat.le_add_left _ _)

theorem positive_factor (g S : Nat) (hs : 0 < S) :
    printedAt g S 2 2 = g * (8 * (2*S) + 1) ∧
    largerAt g S 2 2 = g * (8 * (2*S) + 1) := by
  unfold printedAt largerAt
  constructor <;> apply congrArg (g * ·) <;> omega

theorem log_bound (g : Nat) (h : 7 ≤ g) :
    g * (8 * (2*geom 7 g) + 1) < 2^(5*g) := by
  have num : 2*geom 7 g < 2^(3*(g+1)) := by
    rw [Nat.pow_mul]
    exact Nat.lt_of_lt_of_le (geom_lt g) (Nat.pow_le_pow_left (by decide) _)
  have a : 8 * (2*geom 7 g) + 1 ≤ 2^(3+3*(g+1)) := by
    rw [Nat.pow_add]
    change _ ≤ 8 * 2^(3*(g+1))
    omega
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_two_pow_self (n := g))) a)
  rw [← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem room (r n : Nat) (h : 3 ≤ r) (small : 3+r < 2^n) :
    7 ≤ 2^r ∧ 5*2^r < countRows n - 4 := by
  have a : 8 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have b : 2^(3+r) < 2^(2^n) := Nat.pow_lt_pow_right (by decide) small
  rw [Nat.pow_add] at b
  change 8*2^r < countRows n at b
  -- Keep the huge right side abstract for the linear calculation.
  suffices ∀ m n : Nat, 8 ≤ m → 8*m < n → 7 ≤ m ∧ 5*m < n - 4 from this _ _ a b
  intro m n u v; omega

theorem positive_small (g r : Nat) (h : 7 ≤ g) (roomy : 5*g < r - 4) {p : Nat} (hp : p ≤ 2) :
    printedAt g (geom 7 g) p 2 < scale r ∧ largerAt g (geom 7 g) p 2 < scale r := by
  have k : g * (8 * (2*geom 7 g) + 1) < scale r :=
    Nat.lt_trans (log_bound g h) (Nat.pow_lt_pow_right (by decide) roomy)
  obtain ⟨a,b⟩ := positive_factor _ _ (geom_pos g (by omega))
  exact ⟨Nat.lt_of_le_of_lt (printed_mono _ _ _ hp) (Nat.lt_of_le_of_lt (Nat.le_of_eq a) k),
    Nat.lt_of_le_of_lt (larger_mono _ _ _ hp) (Nat.lt_of_le_of_lt (Nat.le_of_eq b) k)⟩

theorem room_eight (k n : Nat) (h : 3 ≤ 3*k) (small : 3 + 3*k < 2^n) :
    7 ≤ eightPow k ∧ 5 * eightPow k < countRows n - 4 := room _ n h small

theorem nine_small {p : Nat} (hp : p ≤ 2) :
    printed 7 4 p 2 < scale (countRows 32) ∧ larger 7 4 p 2 < scale (countRows 32) := by
  have r : 7 ≤ eightPow (2^24) ∧ 5 * eightPow (2^24) < countRows 32 - 4 :=
    room_eight (2^24) 32 (by decide) (by decide)
  rw [← g_four] at r
  exact positive_small _ _ r.1 r.2 hp

end Matching.StirlingBound
