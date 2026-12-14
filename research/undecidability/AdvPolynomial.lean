import AdvTrim

/-! Polynomials in positive Church inputs. Only addition and
multiplication by a coordinate are needed. -/
namespace Matching.Adversary.Powers

variable {J : Type}

/-- A coordinate x j codes the positive integer x j + 1. -/
abbrev Point (J : Type) := J → Nat

def ones : Point J := fun _ => 0
def twos : Point J := fun _ => 1

inductive Poly (J : Type) where
  | zero
  | one
  | plus (p q : Poly J)
  | times (j : J) (p : Poly J)

def weight : Poly J → Point J → Nat
  | .zero, _ => 0
  | .one, _ => 1
  | .plus p q, x => weight p x + weight q x
  | .times j p, x => (x j + 1) * weight p x

def product : List J → Point J → Nat
  | [], _ => 1
  | j :: js, x => (x j + 1) * product js x

theorem empty_weight {p : Poly J} (h : weight p ones = 0) (x : Point J) :
    weight p x = 0 := by
  induction p with
  | zero => rfl
  | one => cases h
  | plus p q left right =>
    rw [weight] at h
    rw [weight,left (by omega),right (by omega)]
  | times j p ih =>
    simp [weight,ones] at h
    rw [weight,ih h,Nat.mul_zero]

theorem one_weight {p : Poly J} (h : weight p ones = 1) :
    ∃ js, ∀ x, weight p x = product js x := by
  induction p with
  | zero => cases h
  | one => exact ⟨[],fun _ => rfl⟩
  | plus p q left right =>
    rw [weight] at h
    by_cases e : weight p ones = 0
    · obtain ⟨js,f⟩ := right (by omega)
      exact ⟨js,fun x => by rw [weight,empty_weight e,Nat.zero_add,f]⟩
    · obtain ⟨js,f⟩ := left (by omega)
      have r : weight q ones = 0 := by omega
      exact ⟨js,fun x => by rw [weight,empty_weight r,Nat.add_zero,f]⟩
  | times j p ih =>
    have e : weight p ones = 1 := by simpa [weight,ones] using h
    obtain ⟨js,f⟩ := ih e
    exact ⟨j :: js,fun x => by rw [weight,f,product]⟩

theorem positive (js : List J) (x : Point J) : 0 < product js x := by
  induction js with
  | nil => exact Nat.lt_succ_self 0
  | cons i _ ih => exact Nat.mul_pos (Nat.succ_pos (x i)) ih

theorem unique {js : List J} (h : product js twos = 2) : ∃ j, js = [j] := by
  cases js with
  | nil => cases h
  | cons j js =>
    cases js with
    | nil => exact ⟨j,rfl⟩
    | cons k rest =>
      have e := positive rest twos
      change 2 * (2 * product rest twos) = 2 at h
      omega

end Matching.Adversary.Powers
