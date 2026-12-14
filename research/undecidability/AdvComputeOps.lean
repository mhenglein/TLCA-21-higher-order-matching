import AdvComputeNat

/-! Tests and arithmetic derived from the small tree language. -/
namespace Matching.Adversary.Run

open Source
variable {I J X Y : Type}
open Tree
variable {s f g h : I → Tree} {t : J → Tree} {p q : Prog} {x y z : Tree}
variable {n m : I → Nat} {b : I → Bool}

theorem Bit.fixed (s : I → Tree) (b : Bool) : Bit s (fun _ => b) := Builds.const _ _

theorem Bit.neg (h : Bit s b) : Bit s (fun i => !(b i)) := by
  refine (h.cond (Bit.fixed _ false) (Bit.fixed _ true)).congr ?_
  intro i
  simp only
  cases b i <;> rfl

theorem Bit.and {c : I → Bool} (h : Bit s b) (k : Bit s c) : Bit s (fun i => b i && c i) := by
  refine (h.cond k (Bit.fixed _ false)).congr ?_
  intro i
  simp only
  cases b i <;> rfl

theorem Bit.or {c : I → Bool} (h : Bit s b) (k : Bit s c) : Bit s (fun i => b i || c i) := by
  refine (h.cond (Bit.fixed _ true) k).congr ?_
  intro i
  simp only
  cases b i <;> rfl

theorem Bit.num (h : Bit s b) : Num s (fun i => (b i).toNat) := by
  refine h.congr ?_
  intro i
  simp only
  cases b i <;> rfl

theorem Num.cond (a : Bit s b) (l : Num s n) (r : Num s m) :
    Num s (fun i => if b i then n i else m i) := by
  refine (a.cond l r).congr ?_
  intro i
  simp only
  split <;> rfl

theorem Num.pred (a : Num s n) : Num s (fun i => n i - 1) := by
  apply Builds.cases a.positive
  · let k := {i // decide (0 < n i) = true}
    have h : Builds (fun i : k => s i.val)
        (fun i => Tree.node nil (num (n i.val - 1))) := by
      refine (a.restrict (fun i : k => i.val)).congr ?_
      intro i
      change num (n i.val) = _
      have e : 0 < n i.val := of_decide_eq_true i.property
      rw [show n i.val = (n i.val - 1)+1 by omega,num]
      simp
    exact h.right
  · refine (Num.fixed _ 0).congr ?_
    intro i
    have e : ¬ 0 < n i.val := of_decide_eq_false i.property
    simp [show n i.val = 0 by omega]

theorem Num.add (a : Num s n) (b : Num s m) : Num s (fun i => n i + m i) := by
  apply b.recur (fun i k => num (n i + k)) a
  have h : Num (recEnv s m (fun i k => num (n i + k))) (fun j => n j.1 + j.2.val) :=
    (Builds.input _).right.right
  exact h.succ

theorem Num.sub (a : Num s n) (b : Num s m) : Num s (fun i => n i - m i) := by
  apply b.recur (fun i k => num (n i - k)) a
  have h : Num (recEnv s m (fun i k => num (n i - k))) (fun j => n j.1 - j.2.val) :=
    (Builds.input _).right.right
  exact h.pred.congr fun j => by simp [Nat.sub_sub]

theorem Num.lt (a : Num s n) (b : Num s m) : Bit s (fun i => decide (n i < m i)) :=
  (b.sub a).positive.congr fun i => by simp [show 0 < m i - n i ↔ n i < m i by omega]

theorem Num.le (a : Num s n) (b : Num s m) : Bit s (fun i => decide (n i ≤ m i)) :=
  (b.lt a).neg.congr fun i => by
    by_cases h : m i < n i
    · simp [h,Nat.not_le_of_lt h]
    · simp [h,Nat.le_of_not_lt h]

theorem Num.eq (a : Num s n) (b : Num s m) : Bit s (fun i => decide (n i = m i)) :=
  ((a.le b).and (b.le a)).congr fun i => by
    simp only
    by_cases e : n i = m i
    · simp [e]
    · rcases Nat.lt_or_gt_of_ne e with l|l
      · simp [Nat.not_le_of_lt l,e]
      · simp [Nat.not_le_of_lt l,e]

end Matching.Adversary.Run
