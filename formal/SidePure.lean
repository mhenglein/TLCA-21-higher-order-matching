import SideCompare

namespace Matching.Side

open Visibility
open CompleteHead (altered exception)

def Uniform (i : Nat) : Ty → Prop
  | .atom j => j = i
  | a ⇒ b => Uniform i a ∧ Uniform i b

variable {a b : Ty} {i n : Nat}

theorem alter_app (f : Family (a ⇒ b)) (g : Obj (a ⇒ b))
    (x : Family a) (u : Obj a) (n : Nat) :
    altered (a := b) (fun k => f k (x k)) n (g u) =
      fun k => altered f n g k (altered x n u k) := by
  funext k
  unfold altered
  split <;> rfl

theorem changed {v : Family a} {u : Obj a} (h : Uniform i a) :
    Compare i n a v u ↔ Safe a v ∧ Safe a (altered v n u) := by
  induction a with
  | atom =>
    exact ⟨fun r => ⟨r.1,r.2 h⟩,fun r => ⟨r.1,fun _ => r.2⟩⟩
  | arr a b ih iu =>
    constructor
    · intro r
      refine ⟨r.1,?_⟩
      intro x p
      have k : altered x n (x (some n)) = x := by
        funext m
        by_cases w : m = some n
        · subst m; simp [altered]
        · simp [altered,w]
      have e := ((iu h.2).mp (r.2 x _ ((ih h.1).mpr ⟨p,by rwa [k]⟩))).2
      rwa [alter_app,k] at e
    · rintro ⟨r,w⟩
      refine ⟨r,?_⟩
      intro x y p
      apply (iu h.2).mpr
      rw [alter_app]
      exact ⟨r _ p.safe,w _ ((ih h.1).mp p).2⟩

theorem keep {v : Family a} (h : Uniform i a) (p : Safe a v) :
    Compare i n a v (v (some n)) := by
  apply (changed h).mpr
  have k : altered v n (v (some n)) = v := by
    funext m
    by_cases w : m = some n
    · subst m; simp [altered]
    · simp [altered,w]
  exact ⟨p,by rwa [k]⟩

theorem uniform (i k : Nat) : Uniform i (Profile.Callback i k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨⟨rfl,rfl⟩,ih⟩

end Matching.Side
