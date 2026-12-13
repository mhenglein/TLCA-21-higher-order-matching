import Reuse
import Levels

namespace Matching.Reuse
open Ground Visibility Counting Examples

theorem count_chain (n j : Nat) (e : Labels (stack j)) :
    tally (Counting.chain n j) e = n * e (mainVar j) := by
  induction n generalizing j with
  | zero => simp [Counting.chain,tally]
  | succ n ih =>
    rw [Counting.chain]
    change max 0 (e (mainVar j) + max 0 (0 + tally (Counting.chain n (j+1))
      (addLabel e 0))) = _
    rw [ih (j+1) (addLabel (a := D) e 0),Nat.zero_max,Nat.zero_max,Nat.zero_add,Nat.succ_mul]
    exact Nat.add_comm _ _

theorem cost_chain (n : Nat) : trips (Counting.chain n 0) = n := by
  unfold trips
  exact (count_chain n 0 (addLabel (a := H) (Γ := []) zeroes 1)).trans (Nat.mul_one n)

theorem limited_chain (n j K : Nat) (r : Roles (stack j)) (q : Bool) :
    Limited K r q (Counting.chain n j) := by
  induction n generalizing j q with
  | zero => exact trivial
  | succ n ih =>
    rw [Counting.chain]
    refine ⟨trivial,?_,trivial,ih (j+1) (more (a := D) r (r (mainVar j))) (r (mainVar j))⟩
    intro _
    unfold trips
    change max 0 (0 + tally (Counting.chain n (j+1)) (addLabel (a := D) zeroes 1)) ≤ K
    rw [count_chain n (j+1) (addLabel (a := D) (Γ := stack j) zeroes 1)]
    change max 0 (0 + n * 0) ≤ K
    simp

theorem uses_chain (n j : Nat) (L : Sig) : Uses L (Counting.chain n j) := by
  induction n generalizing j with
  | zero => exact Or.inr ⟨0,rfl,rfl⟩
  | succ n ih => exact ⟨trivial,trivial,ih _⟩

theorem exact_count (n K : Nat) : HasBound (tests n) K ↔ n ≤ K := by
  constructor
  · rintro ⟨σ,s,h⟩
    have eq := forced n σ (h .vz).1 s
    have l : Limited K closedRoles false (σ (a := Y) .vz) := (h .vz).2.2
    rw [eq] at l
    have t : trips (Counting.chain n 0) ≤ K := l.1 rfl
    rwa [cost_chain] at t
  · intro p
    refine ⟨_,solves n,?_⟩
    intro a i
    change Var [Y] a at i
    cases i with
    | vs i => cases i
    | vz =>
      refine ⟨.lam (chain_long _ _),uses_chain _ _ _,?_,limited_chain n 0 K (more (a := H) closedRoles false) false⟩
      intro _
      rwa [cost_chain]

theorem outside_rank (n : Nat) (r : Nat → Nat) : ¬ FunctionRank (tests n) r := by
  intro h
  have z : allowed (countFunctions r) true Y := h Y List.mem_cons_self
  have le : 1 + r 0 ≤ r 0 := z.1.1
  omega

theorem decide_chain (n : Nat) : decideWith (tests n) n = true :=
  (decideWith_iff (fun _ => (exact_count n n).mpr (Nat.le_refl n))).mpr
    ⟨_,solves n⟩

end Matching.Reuse
