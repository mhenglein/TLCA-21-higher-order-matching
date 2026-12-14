import AdvProbeIterator

/-! Three positive levels. Numerical circuits need only distinguish
one, two and larger answers. The separate level zero is used for
offsets, never for a circuit input. -/
namespace Matching.Adversary.Probe

open Trace (Base)
open Powers (offset power)

inductive Level
  | one | two | big
  deriving DecidableEq, Repr

def Level.num : Level → Nat
  | .one => 1
  | .two => 2
  | .big => 3

def Level.of (n : Nat) : Level :=
  if n ≤ 1 then .one else if n = 2 then .two else .big

def Level.add (x y : Level) : Level := .of (x.num + y.num)
def Level.mul (x y : Level) : Level := .of (x.num * y.num)

theorem Level.positive (x : Level) : 0 < x.num := by cases x <;> decide
theorem Level.bound (x : Level) : x.num ≤ 3 := by cases x <;> decide
theorem Level.onto (x : Level) : Level.of x.num = x := by cases x <;> rfl

theorem Level.truncate {n : Nat} (h : 0 < n) :
    (Level.of n).num = min n 3 := by
  unfold Level.of
  split
  · change 1 = _; omega
  · split
    · change 2 = _; omega
    · change 3 = _; omega

theorem Level.add_num (x y : Level) : (x.add y).num = min (x.num + y.num) 3 := by
  cases x <;> cases y <;> rfl

theorem Level.mul_num (x y : Level) : (x.mul y).num = min (x.num * y.num) 3 := by
  cases x <;> cases y <;> rfl

def cap : Base → Nat
  | none => 3
  | some n => min n 3

theorem cap_bound (x : Base) : cap x ≤ 3 := by
  cases x with
  | none => exact Nat.le_refl _
  | some n => exact Nat.min_le_right n 3

theorem cap_small {x : Base} {n : Nat} (h : cap x = n) (b : n < 3) : x = some n := by
  cases x <;> simp only [cap] at h
  · omega
  · congr 1; omega

theorem cap_offset (n : Nat) (x : Base) :
    cap (offset n x) = min (n + cap x) 3 := by
  cases x with
  | none => exact (Nat.min_eq_right (show 3 ≤ n + 3 by omega)).symm
  | some i =>
    change min (n+i) 3 = min (n + min i 3) 3
    omega

theorem cap_shift {u v : Base} (h : cap u = cap v) {n m : Nat}
    (k : min n 3 = min m 3) : cap (offset n u) = cap (offset m v) := by
  rw [cap_offset,cap_offset,h]
  omega

theorem min_mul {n m i j : Nat} (h : min n 3 = min m 3) (k : min i 3 = min j 3) :
    min (n*i) 3 = min (m*j) 3 := by
  by_cases l : n = 0
  · simp [l,show m = 0 by omega]
  by_cases r : i = 0
  · simp [r,show j = 0 by omega]
  by_cases a : n = m ∧ i = j
  · rw [a.1,a.2]
  have f := Nat.le_mul_of_pos_right n (show 0 < i by omega)
  have g := Nat.le_mul_of_pos_left i (show 0 < n by omega)
  have b := Nat.le_mul_of_pos_right m (show 0 < j by omega)
  have c := Nat.le_mul_of_pos_left j (show 0 < m by omega)
  omega

theorem cap_iterate (f : Base → Base) (d : Nat)
    (h : ∀ x, cap (f x) = cap (offset d x)) (n : Nat) (x : Base) :
    cap (power f n x) = cap (offset (n*d) x) := by
  induction n with
  | zero => rw [power,Nat.zero_mul,Powers.offset_zero]
  | succ n ih =>
    rw [power,h,Nat.succ_mul,Nat.add_comm (n*d),← Powers.offset_add]
    exact cap_shift ih rfl

end Matching.Adversary.Probe
