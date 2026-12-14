import AdvQueueOrder

/-! A deterministic finite controller monitors pushes and pops of a
binary FIFO queue. The choice of action and of the pushed bit is free.
Runs must finish in an accepting state with the queue empty. -/
namespace Matching.Adversary.Queue

open Colours (Pattern)

structure Machine (m : Nat) where
  start : Fin m
  final : Fin m → Bool
  put : Fin m → Bool → Fin m
  get : Fin m → Bool → Fin m

variable {m n : Nat}

inductive Runs (M : Machine m) : Fin m → List Bool → Prop where
  | stop {s} : M.final s = true → Runs M s []
  | put {s q} (b : Bool) : Runs M (M.put s b) (q ++ [b]) → Runs M s q
  | get {s q b} : Runs M (M.get s b) q → Runs M s (b :: q)

def acceptsQueue (M : Machine m) := Runs M M.start []

def dataGame (M : Machine m) : Game (Fin m) :=
  ⟨M.start,M.final,fun s b _ => (mark false b,M.put s b),fun s i => M.get s (rightBit i)⟩

/-- Position zero is the most recent write. Only the prefix up to
the queue length matters when interpreting data at pending positions. -/
structure Stored (u : Pattern n) (q : List Bool) : Prop where
  bound : q.length ≤ n
  atPos : ∀ i : Fin n, i.val < q.length → q.reverse[i.val]? = some (rightBit (u i))

variable {u : Pattern n} {q : List Bool} {b : Bool}

theorem Stored.push (r : Stored u q) (b : Bool) :
    Stored (extendBy (mark false b) u) (q ++ [b]) := by
  constructor
  · simpa using Nat.succ_le_succ r.bound
  · intro i h
    rw [List.reverse_append]
    cases i using Fin.cases with
    | zero => cases b <;> rfl
    | succ i =>
      change q.reverse[i.val]? = some (rightBit (u i))
      apply r.atPos
      simpa using h

theorem Stored.pop (r : Stored u (b :: q)) : Stored u q := by
  constructor
  · exact Nat.le_of_succ_le r.bound
  · intro i h
    have p := r.atPos i (by simpa using Nat.lt_succ_of_lt h)
    rw [List.reverse_cons,List.getElem?_append_left (by simpa using h)] at p
    exact p

theorem Stored.first (r : Stored u (b :: q)) (j : Fin n) (e : j.val = q.length) :
    rightBit (u j) = b := by
  have p := r.atPos j (by simp [e])
  rw [List.reverse_cons,List.getElem?_append_right (by simp [e])] at p
  simpa [e] using p.symm

theorem data_write (M : Machine m) (w : Plan (n+1)) (s : Fin m) (b : Bool) :
    wins (dataGame M) (.write b w) s u ↔
      wins (dataGame M) w (M.put s b) (extendBy (mark false b) u) :=
  ⟨fun h => h false,fun h _ => h⟩

theorem data_read (M : Machine m) (w : Plan n) (s : Fin m) (j : Fin n) :
    wins (dataGame M) (.read j w) s u ↔ wins (dataGame M) w (M.get s (rightBit (u j))) u :=
  Iff.rfl

end Matching.Adversary.Queue
