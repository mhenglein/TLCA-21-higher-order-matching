import AdvQueueCut

/-! Extending the write history by one edge either leaves all bits
zero, or increments the length of the final run of ones. -/
namespace Matching.Adversary.Queue

open Colours (Pattern)
variable {n : Nat}

def nextCut (c : Nat) (d : Bool) := if bit c 0 || d then c + 1 else 0

theorem next_tail (c : Nat) (d : Bool) :
    bit (nextCut c d) 0 = (bit c 0 || d) := by
  unfold nextCut
  split
  · next h => rw [h]; simp [bit]
  · next h => exact (Bool.eq_false_iff.mpr h).symm

theorem next_bit (c : Nat) (d : Bool) (i : Nat) :
    bit (nextCut c d) (i+1) = bit c i := by
  unfold nextCut
  split
  · simp [bit]
  · next h =>
    simp [bit] at h
    simp [bit,h.1]

theorem next_tags (c : Nat) (d : Bool) :
    tags (n+1) (nextCut c d) = extendBy (mark (bit c 0) (bit c 0 || d)) (tags n c) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change mark (bit _ (0+1)) (bit _ 0) = mark _ _
    rw [next_tail,next_bit]
  | succ i =>
    change mark (bit _ (i.val+1+1)) (bit _ (i.val+1)) = mark _ _
    rw [next_bit,next_bit]

theorem writing (w : Plan (n+1)) (b : Bool) (c k : Nat) :
    wins fifo (.write b w) (cursors c k) (tags n c) ↔
      ∀ d, wins fifo w (cursors (nextCut c d) (k+1)) (tags (n+1) (nextCut c d)) := by
  rw [wins]
  apply forall_congr'
  intro d
  rw [cursors,cursors,next_tags,next_tail,next_bit]
  rfl

theorem ordered_write (w : Plan (n+1)) (b : Bool) (k : Nat) :
    ordered (.write b w) k ↔ ordered w (k+1) := by
  constructor
  · intro h c a
    cases c with
    | zero => exact (writing _ _ _ _).mp (h 0 (Nat.zero_le _)) false
    | succ c =>
      have p := (writing _ _ _ _).mp (h c (by omega)) true
      simpa [nextCut] using p
  · intro h c a
    apply (writing _ _ _ _).mpr
    intro d
    apply h
    unfold nextCut
    split <;> omega

theorem ordered_empty (w : Plan 0) : ordered w 0 ↔ won fifo w := by
  have e : tags 0 0 = Fin.elim0 := by funext i; exact Fin.elim0 i
  constructor
  · intro p
    have r := p 0 (by omega)
    rw [e] at r
    exact r
  · intro p c h
    obtain rfl : c = 0 := by omega
    rw [e]
    exact p

end Matching.Adversary.Queue
