import AdvQueueReduction

/-! A step can use any earlier state. Writing also saves a tag.
The final state determines one chain of predecessors. We keep a
placeholder for each write outside this chain. -/
namespace Matching.Adversary.Queue

open Colours (Hue Pattern)

inductive Graph : Nat → Nat → Type where
  | stop {k n} (s : Fin k) : Graph k n
  | write {k n} (s : Fin k) (b : Bool) (w : Graph (k+1) (n+1)) : Graph k n
  | read {k n} (s : Fin k) (j : Fin n) (w : Graph (k+1) n) : Graph k n

inductive Slice : Nat → Type where
  | stop {n} : Slice n
  | write {n} (b : Bool) (w : Slice (n+1)) : Slice n
  | skip {n} (w : Slice (n+1)) : Slice n
  | read {n} (j : Fin n) (w : Slice n) : Slice n

variable {k n : Nat} {α : Type}

def slice : {k n : Nat} → Graph k n → Fin k × Slice n
  | _, _, .stop i => (i,.stop)
  | _, _, .write i b w =>
      let u := slice w
      Fin.cases (i,.write b u.2) (fun j => (j,.skip u.2)) u.1
  | _, _, .read i j w =>
      let u := slice w
      Fin.cases (i,.read j u.2) (fun l => (l,u.2)) u.1

def satisfies (g : Game α) : {k n : Nat} → Graph k n → (Fin k → α) → Pattern n → Prop
  | _, _, .stop i, s, _ => g.ok (s i) = true
  | _, _, .write i b w, s, x => ∀ d,
      satisfies g w (extendBy (g.put (s i) b d).2 s) (extendBy (g.put (s i) b d).1 x)
  | _, _, .read i j w, s, x => satisfies g w (extendBy (g.get (s i) (x j)) s) x

def solved (g : Game α) (w : Graph 1 0) :=
  satisfies g w (fun _ => g.start) Fin.elim0

/-- A step outside the chain has its own state and bit. Keep the
universal branch even though we no longer know that state. -/
def follows (g : Game α) : {n : Nat} → Slice n → α → Pattern n → Prop
  | _, .stop, s, _ => g.ok s = true
  | _, .write b w, s, x => ∀ d,
      follows g w (g.put s b d).2 (extendBy (g.put s b d).1 x)
  | _, .skip w, s, x => ∃ v b, ∀ d, follows g w s (extendBy (g.put v b d).1 x)
  | _, .read j w, s, x => follows g w (g.get s (x j)) x

theorem ancestor (g : Game α) (w : Graph k n) (s : Fin k → α) (x : Pattern n)
    (h : satisfies g w s x) : follows g (slice w).2 (s (slice w).1) x := by
  induction w with
  | stop => exact h
  | write i b w ih =>
    have p (d) := ih _ _ (h d)
    rw [slice]
    generalize slice w = u at *
    rcases u with ⟨j,t⟩
    cases j using Fin.cases with
    | zero => exact fun d => p d
    | succ j => exact ⟨s i,b,fun d => p d⟩
  | read i j w ih =>
    have p := ih _ _ h
    rw [slice]
    generalize slice w = u at *
    rcases u with ⟨l,t⟩
    cases l using Fin.cases <;> exact p

end Matching.Adversary.Queue
