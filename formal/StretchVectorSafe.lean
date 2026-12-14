import StretchVector

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility
open CompleteHead (altered)

variable {a b : Ty} {i m r n : Nat} {f : Family (Iter a b m)}

theorem safe_pour (h : Safe (Iter a b m) f) (v : Mode → Vec m (Obj a))
    (p : ∀ j, Safe a (fun k => v k j)) :
    Safe b (fun k => pour (a := a) (b := b) (f k) (v k)) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    exact ih (h _ (p 0)) (fun k j => v k j.succ) (fun _ => p _)

theorem safe_vector (h : ∀ v : Mode → Vec m (Obj a), (∀ j, Safe a (fun k => v k j)) →
    Safe b (fun k => pour (a := a) (b := b) (f k) (v k))) : Safe (Iter a b m) f := by
  induction m with
  | zero => exact h (fun _ => Fin.elim0) (fun j => Fin.elim0 j)
  | succ m ih =>
    intro x p
    apply ih
    intro v q
    apply h (fun k => Fin.cases (x k) (v k))
    intro j
    cases j using Fin.cases with
    | zero => exact p
    | succ j => exact q j

theorem altered_pour (f : Family (Iter a b m)) (n : Nat) (z : Obj (Iter a b m))
    (v : Mode → Vec m (Obj a)) :
    (fun k => pour (a := a) (b := b) (altered f n z k) (v k)) =
      altered (a := b) (fun k => pour (a := a) (b := b) (f k) (v k)) n
        (pour (a := a) (b := b) z (v (some n))) := by
  funext k
  unfold altered
  split
  · next p => rw [p]
  · rfl

theorem altered_ap (f : Family (a ⇒ b)) (n : Nat) (z : Obj (a ⇒ b)) (x : Family a) :
    (fun k => altered f n z k (x k)) =
      altered (a := b) (fun k => f k (x k)) n (z (x (some n))) := by
  funext k
  unfold altered
  split
  · next p => rw [p]
  · rfl

end Matching.StretchOps
