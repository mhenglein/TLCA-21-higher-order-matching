import SegmentStack

namespace Matching.Segment

open Matching.Examples (A)
open Loft.Limit (D J S K Y)
open Profile (Mask Keeps full enable left)

variable {Γ Δ Ξ : Ctx} {a : Ty} {n j : Nat}

def probe : Tm Γ J :=
  .lam (.app (.con 1 : Tm _ D) (.app (.var .vz) (.con 2)))

def output (b : Bool) : Tm Γ A :=
  .app (.con 1 : Tm _ D) (if b then .app (.con 1 : Tm _ D) (.con 2) else .con 2)

def candidate (m : Mask) (n : Nat) : Tm [] (Y ⇒ A) :=
  .lam (stack m n 0 (.var .vz) probe)

def asked (m : Mask) (n : Nat) : Tm [] A := .app (candidate m n) (gate true)

theorem form (n : Nat) : Long (candidate full n) :=
  .lam (long _ _ _ (.lam (.base (.app (.con _) (.base (.app (.var _) (.base (.con _))))))))

theorem result (m : Mask) (n : Nat) :
    Conv (asked m n) (output (allOn m n 0)) := by
  unfold asked candidate
  refine (Conv.beta _ _).trans ?_
  rw [stack_sub]
  refine (read m n 0 probe).trans ?_
  cases allOn m n 0 <;> exact conv_iff.mpr rfl

theorem full_on (n j : Nat) : allOn full n j = true := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [allOn,ih,full]

theorem yes (n : Nat) : Conv (asked full n) (output true) := by
  have v := result full n
  rwa [full_on] at v

theorem iff_on (m : Mask) (n : Nat) :
    Conv (asked full n) (asked m n) ↔ allOn m n 0 = true := by
  have h := result m n
  constructor
  · intro p
    have e := (yes n).symm.trans (p.trans h)
    cases z : allOn m n 0 with
    | true => rfl
    | false =>
      rw [z] at e
      have v := e.same_nf
      change Code.app A (.con 1) (.app A (.con 1) (.con 2)) = .app A (.con 1) (.con 2) at v
      cases v
  · intro k
    rw [k] at h
    exact (yes n).trans h.symm

end Matching.Segment
