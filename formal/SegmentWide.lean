import SegmentActive

namespace Matching.Segment

open Matching.Examples (A)
open Loft.Limit (D J S K Y)
open Profile (Mask Keeps full enable left)

variable {Γ Δ Ξ : Ctx} {a : Ty} {n j : Nat}

open Live (narrow width ExistsWidth)

theorem consume {k : Nat} (n j : Nat) (x : Var Γ Y) (W : Tm Γ J)
    (h : narrow k (stack full n j (.var x) W) = true) :
    width W + n + 1 ≤ k := by
  induction n generalizing Γ j with
  | zero =>
    rw [stack,narrow,Bool.and_eq_true,narrow] at h
    have p := (Bool.and_eq_true _ _).mp h.2
    have a := (Bool.and_eq_true _ _).mp p.2
    exact Nat.le_trans (grows (end_refs W)) (Live.root a.2)
  | succ n ih =>
    rw [stack,narrow,Bool.and_eq_true,narrow] at h
    have p := (Bool.and_eq_true _ _).mp h.2
    have a := (Bool.and_eq_true _ _).mp p.2
    have b := ih (j+1) (.vs x) (carry W) a.2
    have v := grows (carry_refs W)
    omega

theorem wide (n : Nat) : narrow n (candidate full n) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [candidate,narrow,Bool.and_eq_true] at h
  have v := consume n 0 .vz probe h.2
  omega

def problem : Problem := ⟨[Y ⇒ A],A,.app (.var .vz) (gate true),output true⟩

theorem solutions (n : Nat) :
    (Y ⇒ A).order = 7 ∧ ExistsWidth problem 0 ∧
    Solves problem (push (candidate full n) empty) ∧ Long (candidate full n) ∧
    narrow n (candidate full n) = false ∧
    ∀ L, Supports n L → n+1 ≤ L.length := by
  refine ⟨rfl,?_,yes n,form n,wide n,fun _ h => lower h⟩
  let z : Tm [] (Y ⇒ A) := .lam (output true)
  refine ⟨push z empty,conv_iff.mpr rfl,?_⟩
  intro a i
  cases i with
  | vz =>
    refine ⟨?_,rfl⟩
    change Long (.lam (output true) : Tm [] (Y ⇒ A))
    exact .lam (.base (.app (.con _) (.base (.app (.con _) (.base (.con _))))))
  | vs j => cases j

end Matching.Segment
