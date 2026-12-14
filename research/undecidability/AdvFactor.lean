import AdvErasure

/-! Two tests on a composite force the same tests on each factor.
In particular there is no cancellation through a non-numeral. -/
namespace Matching.Adversary.Powers

open Trim

variable {J : Type}

theorem minimum (p : Poly J) (x : Point J) : weight p ones ≤ weight p x := by
  induction p with
  | zero | one => exact Nat.le_refl _
  | plus _ _ a b => exact Nat.add_le_add a b
  | times j p h =>
    change 1 * weight p ones ≤ (x j + 1) * weight p x
    rw [Nat.one_mul,Nat.succ_mul]
    omega

theorem big (j : J) (js : List J) (m : Nat) :
    m + 1 ≤ product (j :: js) (fun _ => m) := by
  have e := Nat.mul_le_mul_left (m+1) (positive js (fun _ => m))
  rw [Nat.mul_one] at e
  exact e

theorem reflect_pair {p : Poly J} {m n : Nat}
    (h : weight p (fun _ => m) = 1) (k : weight p (fun _ => n) = 2) :
    m = 0 ∧ n = 1 := by
  have e : weight p ones = 1 := by
    have i := minimum p (fun _ => m)
    by_cases q : weight p ones = 0
    · rw [empty_weight q] at h; cases h
    · omega
  obtain ⟨js,r⟩ := one_weight e
  cases js with
  | nil => rw [r,product] at k; cases k
  | cons j js =>
    have a := big j js m
    have b := big j js n
    rw [← r,h] at a
    rw [← r,k] at b
    have d : m ≠ n := by intro z; subst n; omega
    omega

theorem unary_poly (t : Tm [] A) :
    (∀ n, observe (.app t (numeral (n+1))) = none) ∨
    ∃ p : Poly Unit, ∀ n, observe (.app t (numeral (n+1))) = some (weight p (fun _ => n)) := by
  have v := good_term (J := Unit) t (fun _ _ => nil) (fun i => nomatch i)
  have g : Ground (J := Unit) (fun x e =>
      eval dark nil t (count (x () + 1)) up (e 0)) :=
    v id _ (numeral_good ()) id _ next_good id _ (coordinate 0)
  have a (n : Nat) : eval dark nil (numeral n) = count n :=
    funext fun f => funext (eval_numeral dark nil n f)
  rcases g with h | ⟨j,p,h⟩
  · left
    intro n
    rw [observe,eval,a]
    exact h (fun _ => n) (fun _ => some 0)
  · right
    refine ⟨p,fun n => ?_⟩
    rw [observe,eval,a]
    exact (h (fun _ => n) (fun _ => some 0)).trans (by simp [offset])

theorem lift_pair (e : Tm [] A) {m n : Nat}
    (p : Conv (.app e (numeral (m+1))) one) (q : Conv (.app e (numeral (n+1))) two) :
    m = 0 ∧ n = 1 := by
  have a : observe (.app e (numeral (m+1))) = some 1 := recognize.mpr p
  have b : observe (.app e (numeral (n+1))) = some 2 := recognize.mpr q
  rcases unary_poly e with h|⟨r,h⟩
  · rw [h] at a; cases a
  · exact reflect_pair (Option.some.inj ((h m).symm.trans a))
      (Option.some.inj ((h n).symm.trans b))

def fixes (e : Tm [] A) := Conv (.app e one) one ∧ Conv (.app e two) two

theorem pull_pair (e s : Tm [] A)
    (p : Conv (.app e (.app s one)) one) (q : Conv (.app e (.app s two)) two) :
    fixes s := by
  rcases unary_poly s with h | ⟨r,h⟩
  · have a := erase e _ (h 0) (n := 1) p
    have b := erase e _ (h 1) (n := 2) q
    cases (a.symm.trans b).same_nf
  · have a : Conv (.app s one) (numeral (weight r ones)) := recognize.mp (h 0)
    have b : Conv (.app s two) (numeral (weight r twos)) := recognize.mp (h 1)
    have x := (Conv.app (Conv.refl e) a.symm).trans p
    have y := (Conv.app (Conv.refl e) b.symm).trans q
    have pos : weight r ones ≠ 0 := by
      intro z
      rw [empty_weight z] at y
      rw [z] at x
      cases (x.symm.trans y).same_nf
    have pos' := minimum r twos
    obtain ⟨m,k⟩ := Nat.exists_eq_succ_of_ne_zero pos
    obtain ⟨n,l⟩ := Nat.exists_eq_succ_of_ne_zero (show weight r twos ≠ 0 by omega)
    rw [k] at a x
    rw [l] at b y
    obtain ⟨rfl,rfl⟩ := lift_pair e x y
    exact ⟨a,b⟩

theorem factors_fix (e s : Tm [] A) :
    (Conv (.app e (.app s one)) one ∧ Conv (.app e (.app s two)) two) ↔
      fixes e ∧ fixes s := by
  constructor
  · rintro ⟨p,q⟩
    have h := pull_pair e s p q
    exact ⟨⟨(Conv.app (.refl _) h.1.symm).trans p,(Conv.app (.refl _) h.2.symm).trans q⟩,h⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    exact ⟨(Conv.app (.refl _) c).trans a,(Conv.app (.refl _) d).trans b⟩

end Matching.Adversary.Powers
