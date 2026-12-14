import StirlingBoundCount

/-! Arithmetic with symbolic exponents. All comparisons involving large
    domains are proved by monotonicity, without computing their members. -/
namespace Matching.StirlingBound

def scale (r : Nat) := 2^(r-4)
def countRows (r : Nat) := 2^(2^r)

theorem sixteen (r : Nat) (h : 4 ≤ r) : 16 * scale r = 2^r := by
  unfold scale
  change 2^4 * 2^(r-4) = _
  rw [← Nat.pow_add, Nat.add_sub_of_le h]

theorem margin (r : Nat) (h : 5 ≤ r) : 4*(r+3) ≤ 2^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases p : 5 ≤ r
    · specialize ih p; rw [Nat.pow_succ]; omega
    · have e : r = 4 := by omega
      subst r; decide

theorem few_codes (r : Nat) (h : 5 ≤ r) :
    3^(scale r + 1) * (2^r + 3) < countRows r := by
  have big := margin r h
  have mul := sixteen r (by omega)
  have a : 3^(scale r + 1) ≤ 2^(2*(scale r+1)) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have b : 2^r + 3 ≤ 2^(r+1) := by rw [Nat.pow_succ]; omega
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul a b)
  rw [← Nat.pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem enough_labels {I : Type} (p : Tests I) (r : Nat) (h : 5 ≤ r)
    (size : p.dom.rows.length = countRows r) (lo : sRows.rows.length ≤ countRows r) :
    2 * (labels p (scale r)).length ≤ 2^(2^r+3) := by
  have big := margin r h
  have mul := sixteen r (by omega)
  have more : 2^r < countRows r := Nat.lt_two_pow_self
  rw [labels_length, size, Nat.pow_add 2 (2^r) 3]
  change _ ≤ countRows r * 8
  omega

theorem avoid_scale {I : Type} (p : Tests I) (r : Nat) (h : 5 ≤ r)
    (size : p.dom.rows.length = countRows r) (lo : sRows.rows.length ≤ countRows r) :
    ∃ H, Avoids p (scale r) H := by
  apply missing_call p _ _ (enough_labels p r h size lo)
  rw [size]; exact few_codes r h

theorem twice {I : Type} (d : Domain I) : d.bits.bits.rows.length = countRows d.rows.length := by
  rw [bits_length,bits_length]; rfl

theorem size_seven : sRows.rows.length = countRows 32 := by
  have h : tuples.rows.length = 32 := by
    rw [tuples,bits_length,show five.rows.length = 5 from List.length_finRange]
  exact (twice tuples).trans (congrArg countRows h)

theorem size_nine : uRows.rows.length = countRows (countRows 32) :=
  (twice sRows).trans (congrArg countRows size_seven)

theorem grows (r : Nat) : r < countRows r :=
  Nat.lt_trans Nat.lt_two_pow_self Nat.lt_two_pow_self

theorem avoid_seven : ∃ H, Avoids seven (2^28) H :=
  avoid_scale seven 32 (by decide) size_seven (Nat.le_of_eq size_seven)

theorem avoid_nine : ∃ H, Avoids nine (scale (countRows 32)) H :=
  avoid_scale nine (countRows 32) (Nat.le_trans (by decide : 5 ≤ 32) (Nat.le_of_lt (grows 32)))
    size_nine (Nat.le_trans (Nat.le_of_eq size_seven) (Nat.le_of_lt (grows _)))

end Matching.StirlingBound
