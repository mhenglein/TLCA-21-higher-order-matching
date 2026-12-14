import AdvGraph

/-! Relabel only the writes on the selected chain. At this point
the pruning operation can fail if a read points outside that chain. -/
namespace Matching.Adversary.Queue

open Colours (Hue Pattern)
variable {n m : Nat} {α : Type}

abbrev Labels (n m : Nat) := Fin n → Option (Fin m)

def save (r : Labels n m) : Labels (n+1) (m+1) :=
  extendBy (some 0) (fun j => (r j).map Fin.succ)

def dropLabel (r : Labels n m) : Labels (n+1) m := extendBy none r

inductive Prune : {n m : Nat} → Labels n m → Slice n → Plan m → Prop where
  | stop {n m : Nat} (r : Labels n m) : Prune r .stop .stop
  | skip {n m : Nat} {r : Labels n m} {w : Slice (n+1)} {p : Plan m} :
      Prune (dropLabel r) w p → Prune r (.skip w) p
  | write {n m : Nat} {r : Labels n m} {w : Slice (n+1)} {p : Plan (m+1)} (b : Bool) :
      Prune (save r) w p → Prune r (.write b w) (.write b p)
  | read {n m : Nat} {r : Labels n m} {w : Slice n} {p : Plan m} {j : Fin n} {i : Fin m} :
      r j = some i → Prune r w p → Prune r (.read j w) (.read i p)

def agreesOn (r : Labels n m) (x : Pattern n) (y : Pattern m) :=
  ∀ j i, r j = some i → x j = y i

variable {r : Labels n m} {x : Pattern n} {y : Pattern m}

theorem agreesOn.skip (k : agreesOn r x y) (c : Hue) :
    agreesOn (dropLabel r) (extendBy c x) y := by
  intro j i h
  cases j using Fin.cases with
  | zero => cases h
  | succ j => exact k j i h

theorem agreesOn.write (k : agreesOn r x y) (c : Hue) :
    agreesOn (save r) (extendBy c x) (extendBy c y) := by
  intro j i h
  cases j using Fin.cases with
  | zero =>
    cases h
    rfl
  | succ j =>
    change (r j).map Fin.succ = some i at h
    cases e : r j with
    | none => rw [e] at h; cases h
    | some a =>
      rw [e] at h
      cases h
      exact k j a e

theorem preserve (g : Game α) {w : Slice n} {p : Plan m} (t : Prune r w p) (s : α)
    (k : agreesOn r x y) (h : follows g w s x) : wins g p s y := by
  induction t generalizing s with
  | stop => exact h
  | skip _ ih =>
    obtain ⟨v,b,u⟩ := h
    exact ih s (k.skip _) (u false)
  | write _ _ ih => exact fun d => ih _ (k.write _) (h d)
  | read e _ ih =>
    rw [follows,k _ _ e] at h
    exact ih _ k h

end Matching.Adversary.Queue
