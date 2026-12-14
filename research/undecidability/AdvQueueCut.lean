import AdvQueuePlan

/-! One cut through the sequence of writes. For every possible cut,
a write reports the two bits at its incident boundaries. Reading an
edge must agree with the current boundary on its left. -/
namespace Matching.Adversary.Queue

open Colours (Hue Pattern)

abbrev Cursor := Option (Bool × Bool)

def mark (a b : Bool) : Hue := if a then 2 else if b then 1 else 0
def leftBit (i : Hue) : Bool := decide (i = 2)
def rightBit (i : Hue) : Bool := decide (i ≠ 0)

theorem mark_bits : ∀ a b : Bool, (a = true → b = true) →
    leftBit (mark a b) = a ∧ rightBit (mark a b) = b := by decide

def fifoPut : Cursor → Bool → Bool → Hue × Cursor
  | none, _, _ => (0,none)
  | some (t,h), _, d => (mark t (t || d),some (t || d,h))

def fifoGet : Cursor → Hue → Cursor
  | none, _ => none
  | some (t,h), i => if leftBit i = h then some (t,rightBit i) else none

def fifo : Game Cursor :=
  ⟨some (false,false),fun s => match s with
    | none => false
    | some (t,h) => t == h, fifoPut, fifoGet⟩

variable {n : Nat}

theorem dead (w : Plan n) (u : Pattern n) : ¬ wins fifo w none u := by
  induction w with
  | stop => exact Bool.false_ne_true
  | read j w ih => exact ih u
  | write b w ih => exact fun k => ih (extendBy 0 u) (k false)

def bit (c i : Nat) : Bool := decide (i < c)

def tags (n c : Nat) : Pattern n :=
  fun j => mark (bit c (j.val+1)) (bit c j.val)

def cursors (c k : Nat) : Cursor := some (bit c 0,bit c k)

def ordered (w : Plan n) (k : Nat) :=
  ∀ c, c ≤ n → wins fifo w (cursors c k) (tags n c)

theorem tag_bits (c : Nat) (i : Fin n) :
    leftBit (tags n c i) = bit c (i.val+1) ∧ rightBit (tags n c i) = bit c i.val := by
  apply mark_bits
  simp only [bit,decide_eq_true_eq]
  omega

theorem reading (w : Plan n) (j : Fin n) (c k : Nat) :
    wins fifo (.read j w) (cursors c k) (tags n c) ↔
      bit c (j.val+1) = bit c k ∧ wins fifo w (cursors c j.val) (tags n c) := by
  rw [wins]
  change wins fifo w (fifoGet (some (bit c 0,bit c k)) (tags n c j)) _ ↔ _
  rw [fifoGet,(tag_bits c j).1,(tag_bits c j).2]
  split
  · next h => exact ⟨fun r => ⟨h,r⟩,fun r => r.2⟩
  · next h => exact ⟨fun r => (dead _ _ r).elim,fun r => (h r.1).elim⟩

theorem separate {k l : Nat} (a : k ≤ n) (b : l ≤ n)
    (h : ∀ c, c ≤ n → bit c k = bit c l) : k = l := by
  have x := h k a
  have y := h l b
  simp [bit] at x y
  omega

theorem ordered_read (w : Plan n) (j : Fin n) (k : Nat) (b : k ≤ n) :
    ordered (.read j w) k ↔ j.val + 1 = k ∧ ordered w j.val := by
  constructor
  · intro p
    have h (c) (a : c ≤ n) := (reading _ _ _ _).mp (p c a)
    exact ⟨separate j.isLt b (fun c a => (h c a).1),fun c a => (h c a).2⟩
  · rintro ⟨rfl,p⟩ c a
    exact (reading _ _ _ _).mpr ⟨rfl,p c a⟩

theorem ordered_stop (k : Nat) (b : k ≤ n) :
    ordered (.stop (n := n)) k ↔ k = 0 := by
  constructor
  · intro h
    apply separate b (Nat.zero_le n)
    intro c m
    have p : (bit c 0 == bit c k) = true := h c m
    exact (eq_of_beq p).symm
  · rintro rfl c _
    change (bit c 0 == bit c 0) = true
    exact beq_self_eq_true _

end Matching.Adversary.Queue
