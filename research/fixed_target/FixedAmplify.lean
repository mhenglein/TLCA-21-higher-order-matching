import FixedThreshold

/-! Repeat the test n times. On translations the two outputs differ
below or at n only for the Church numeral one. Constant steps are
idempotent and give the same result on both sides. -/
namespace Matching.Fixed.Observation

open Scan (N O D P)
open HOM.PCP (Input Solution)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty}
open Scan (One)
open Adversary.Powers (numeral)
open Adversary.Powers (power Counts dark up observe recognize eval_numeral)

def doubleStep (b : Bool) : Tm (O::D::C::Γ) D :=
  if b then .lam (.app (.var (.vs (.vs .vz))) (.app (.var (.vs (.vs .vz))) (.var .vz)))
  else .var (.vs .vz)

def transform (b : Bool) : Tm Γ (C ⇒ C) :=
  .lam (.lam (.lam (.app (.app (.var (.vs (.vs .vz))) skip)
    (.app (.app (.var (.vs (.vs .vz))) (doubleStep b)) (.var .vz)))))

def amplify (n : Nat) (b : Bool) : Tm [] (C ⇒ C) :=
  .lam (Adversary.Powers.join (numeral n) (.app (transform b) (.var .vz)))

def twice (b : Bool) (f : Nat → Nat) := if b then f ∘ f else f

def testFn (q : Tm [] C) (b : Bool) (f : Nat → Nat) (x : Nat) : Nat :=
  value q id (value q (twice b f) x)

theorem amp_eval (q : Tm [] C) (n : Nat) (b : Bool) (f : Nat → Nat) (x : Nat) :
    value (.app (amplify n b) q) f x = power (testFn q b f) n x := by
  let e : Assignment N [C] := extend (a := C) (value q) Scan.Empty
  have eq : eval colors e (.app (transform b) (.var .vz)) f = testFn q b f := by
    cases b <;> rfl
  rw [← eq]
  exact eval_numeral colors e n _ _

theorem power_add (n a x : Nat) :
    power (fun y => a + y) n x = n * a + x := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power,ih,Nat.succ_mul]
    omega

theorem large (n d : Nat) (p : 0 < n) (q : 1 < d) : n < n * d :=
  by simpa using Nat.mul_lt_mul_of_pos_left q p

theorem test_translation {q : Tm [] C} (h : ¬ Conv q one) (d n x : Nat) (p : 0 < n) :
    (cut n).r (power (testFn q false (fun y => y + d)) n x)
      (power (testFn q true (fun y => y + d)) n x) := by
  obtain ⟨k,m,l,e,w⟩ := view q
  have a : testFn q false (fun y => y + d) = fun y => run q 0 (run q d y) := rfl
  have b : testFn q true (fun y => y + d) = fun y => run q 0 (run q (d+d) y) := by
    have v : twice true (fun y => y + d) = fun y => y + (d+d) :=
      funext fun _ => Nat.add_assoc _ _ _
    unfold testFn
    rw [v]
    rfl
  rw [a,b]
  simp only [e,Nat.mul_zero,Nat.add_zero]
  cases l with
  | false => exact Or.inl rfl
  | true =>
    simp only [↓reduceIte,← Nat.add_assoc,power_add,Nat.mul_add m d d]
    by_cases z : m*d = 0
    · left
      simp [z]
    right
    have big : 1 < k + (k + m*d) := by
      by_cases a : k = 0
      · have u : 1 < m := by
          have g : m ≠ 1 := by
            intro e
            subst m
            exact h (w a rfl)
          have pos := Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero z)
          omega
        have b := Nat.mul_le_mul_left m (Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero z))
        rw [Nat.mul_one] at b
        omega
      · omega
    constructor <;> apply Nat.lt_add_right <;> apply large _ _ p <;> omega

end Matching.Fixed.Observation
