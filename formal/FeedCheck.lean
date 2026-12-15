import RepeatedFeed

/-! The user need not supply a smaller left term. Compute it and
    check the round trip by open conversion before using order three. -/
namespace Matching.RepeatedFeed
open Sections

variable {a b c t : Ty}

def lower (a b c : Ty) : (n : Nat) → Tm [op (higher a b n) b c] t → Tm [op a b c] t
  | 0, w => w
  | n+1, w => lower a b c n (fill (restore (higher a b n) b c) w)

theorem down (n : Nat) {w v : Tm [op (higher a b n) b c] t} (h : Conv w v) :
    Conv (lower a b c n w) (lower a b c n v) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (h.subst (push (restore _ _ _) empty))

theorem up {q r : Tm [op a b c] t} (h : Conv q r) (n : Nat) :
    Conv (raise q n) (raise r n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.subst (push (applyTo _ _ _) empty)

theorem round (q : Tm [op a b c] t) (n : Nat) :
    Conv (lower a b c n (raise q n)) q := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    let s := higher a b n
    have h : Conv (sub (push (restore s b c) empty) (applyTo s b c)) (.var .vz) :=
      conv_iff.mpr rfl
    exact (down (a := a) n (rebuilt h (raise q n))).trans ih

def accepts (a b c : Ty) (n : Nat) (v : Tm [op (higher a b n) b c] t) :=
  check v (raise (lower a b c n v) n)

theorem accepts_iff (a b c : Ty) (n : Nat) (v : Tm [op (higher a b n) b c] t) :
    accepts a b c n v = true ↔ ∃ q : Tm [op a b c] t, Conv v (raise q n) := by
  rw [accepts,check_iff]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨q,h⟩
    exact h.trans (up ((down n h).trans (round q n)).symm n)

theorem transfer {n : Nat} {v : Tm [op (higher a b n) b c] t}
    (h : accepts a b c n v = true) (u : Tm [] t) :
    Solvable (Focus.problem v u) ↔ Solvable (Focus.problem (lower a b c n v) u) := by
  have e := check_iff.mp h
  refine Iff.trans ?_ (equivalent _ u n)
  exact ⟨fun ⟨σ,s⟩ => ⟨σ,(e.symm.subst σ).trans s⟩,
    fun ⟨σ,s⟩ => ⟨σ,(e.subst σ).trans s⟩⟩

abbrev high (i j k n : Nat) := op (higher (.atom i) (.atom j) n) (.atom j) (.atom k)

def attempt (i j k n : Nat) (v : Tm [high i j k n] t) (u : Tm [] t) : Option Bool :=
  if accepts (.atom i) (.atom j) (.atom k) n v then
    some (solve (lower (.atom i) (.atom j) (.atom k) n v) u)
  else none

theorem verdict {i j k n : Nat} {v : Tm [high i j k n] t} {u : Tm [] t} {r : Bool}
    (h : attempt i j k n v u = some r) : r = true ↔ Solvable (Focus.problem v u) := by
  rw [attempt] at h
  split at h
  · next e =>
    rw [← Option.some.inj h]
    exact (decision (lower (.atom i) (.atom j) (.atom k) n v) u 0).trans (transfer e u).symm
  · cases h

theorem covered {i j k n : Nat} {v : Tm [high i j k n] t}
    (h : accepts (.atom i) (.atom j) (.atom k) n v = true) (u : Tm [] t) :
    ∃ r, attempt i j k n v u = some r ∧ (r = true ↔ Solvable (Focus.problem v u)) := by
  have z : attempt i j k n v u = some (solve (lower (.atom i) (.atom j) (.atom k) n v) u) := by
    rw [attempt,ite_eq_left h]
  exact ⟨_,z,verdict z⟩

end Matching.RepeatedFeed
