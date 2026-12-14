import AdvSwitchWorld

/-! Three pointwise comparisons. Whenever p id shifts its input,
replacing a shift by its value at the current endpoint keeps success,
weakly decreases the count and does not introduce a new zero. -/
namespace Matching.Adversary.Switch

open Trim
open Powers (Model Tape offset offset_zero)

variable {J : Type}

def live : Order where
  R x y := x ≠ none → y ≠ none
  refl _ := id
  move := by
    intro n x y
    cases x <;> cases y <;> simp [offset]

def positive : Order where
  R x y := x = some 0 → y = some 0
  refl _ := id
  move := by
    intro n x y h
    cases n with
    | zero => rw [offset_zero,offset_zero]; exact h
    | succ n =>
      intro k
      cases x with
      | none => cases k
      | some m =>
        have e : n+1+m = 0 := Option.some.inj k
        omega

def smaller : Order where
  R x y := ∀ m, y = some m → ∃ n, x = some n ∧ n ≤ m
  refl := fun _ m e => ⟨m,e,Nat.le_refl _⟩
  move := by
    intro k x y h m e
    cases y with
    | none => cases e
    | some j =>
      obtain ⟨n,rfl,g⟩ := h j rfl
      exact ⟨k+n,rfl,(Option.some.inj e) ▸ Nat.add_le_add_left g k⟩

def blank : Tape := fun _ => none

theorem moving {v : Col J U} (r : Safe v) (k : v lo blank (some 0) ≠ none) : Moves v := by
  rcases unary r with ⟨a,h,g⟩|m
  · exfalso
    apply k
    erw [g]
    rcases h with h|⟨j,w,_,h⟩
    · exact h _ _
    · rw [h]; rfl
  · exact m

theorem zero_eval (m : Nat) : offset m (some 0) = some m := rfl

theorem lit {p : Model C} (h : related live C p p) (e : p id (some 0) ≠ none) (n : Nat) :
    p (offset n) (some 0) ≠ none ∧ p (fun _ => some n) (some 0) ≠ none := by
  constructor
  · have a : related live U id (offset n) := by
      intro x y u i
      have q : y ≠ none := u i
      cases y
      · exact (q rfl).elim
      · exact fun k => nomatch k
    exact h _ _ a _ _ (live.refl _) e
  · have a : related live U id (fun _ => some n) := fun _ _ _ _ k => nomatch k
    exact h _ _ a _ _ (live.refl _) e

theorem less {p : Model C} (h : related smaller C p p) {n a b : Nat}
    (l : p (fun _ => some n) (some 0) = some a)
    (r : p (offset n) (some 0) = some b) : a ≤ b := by
  have u : related smaller U (fun _ => some n) (offset n) := by
    intro x y _ m e
    cases y with
    | none => cases e
    | some i =>
      have k : n + i = m := Option.some.inj e
      exact ⟨n,rfl,by omega⟩
  obtain ⟨j,v,w⟩ := h _ _ u _ _ (smaller.refl (some 0)) b r
  exact (Option.some.inj (v.symm.trans l)) ▸ w

theorem stays {p : Model C} (h : related positive C p p) {d m : Nat}
    (k : p id (some 0) = some d)
    (l : p (fun _ => some (m+d)) (some 0) = some 0) :
    p (offset (m+d)) (some 0) = some 0 := by
  by_cases e : m+d = 0
  · have f : offset 0 = id := funext offset_zero
    erw [e,f,k,show d = 0 by omega]
  · have u : related positive U (fun _ => some (m+d)) (offset (m+d)) :=
      fun _ _ _ j => False.elim (e (Option.some.inj j))
    exact h _ _ u _ _ (positive.refl (some 0)) l

end Matching.Adversary.Switch
