import FixedRow

/-! Turn each Boolean target into a demand for Church one. A zero
test gets a single successor. Multiplication then conjoins all tests. -/
namespace Matching.Fixed

open Scan (GT GV GTm mono O D N)
open TypedSpines (arrows)
variable {a b : GT} {g d : List GT} {Γ Δ : Ctx} {ts : List GT}
open Adversary.Trim (C one)
open Adversary.Powers (numeral)
open GroundConversion (ev emptyEnv)
variable {K : Nat → Type}
open Adversary.Powers (Counts up nil dark observe recognize join join_one)
variable {S : Ty}

def Counted (u : Option Nat) (v : Nat) := u = some v

theorem counted_up : Link (K := Counts) Counted uTy up Nat.succ := by
  intro u n h
  change u = some n at h
  rw [h]
  rfl

theorem forward (r : HOM.Row ts) (v : GTm [] (arrows ts)) (h : r.Holds v) :
    Conv (sub (push (witness v) empty) (row (HOM.Surface.left r))) (numeral r.target.toNat) := by
  apply recognize.mp
  rw [← (row_holds r v).mp h]
  exact row_link Counted dark nil _ v (witness v) up (some 0) rfl counted_up
    (witness_link Counted dark v nil _ _ rfl counted_up)

theorem backward (r : HOM.Row ts) (w : Tm [] (New (arrows ts)))
    (h : Conv (sub (push w empty) (row (HOM.Surface.left r))) (numeral r.target.toNat)) :
    r.Holds (Scan.recover (close w)) := by
  have k := Scan.recovery (close w)
  have e := row_link (K := N) Eq Scan.constants Scan.Empty (HOM.Surface.left r)
    (Scan.recover (close w)) w Nat.succ 0 rfl (fun _ _ z => congrArg Nat.succ z)
    ((same_iff _ _ _).mpr k)
  apply (row_holds _ _).mpr
  rw [← e]
  erw [h.semantic Scan.constants,Adversary.Powers.eval_numeral]
  cases r.target <;> rfl

def inc : Tm Γ (C ⇒ C) :=
  .lam (.lam (.lam (.app (.var (.vs .vz))
    (.app (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))) (.var .vz)))))

def calibrate (b : Bool) (t : Tm Γ C) : Tm Γ C := if b then t else .app inc t

theorem calibrate_sub (b : Bool) (t : Tm Γ C) (σ : Sub Γ Δ) :
    sub σ (calibrate b t) = calibrate b (sub σ t) := by cases b <;> rfl

theorem calibrate_one (b : Bool) (t : Tm [] C) :
    Conv (calibrate b t) one ↔ Conv t (numeral b.toNat) := by
  cases b with
  | true => exact Iff.rfl
  | false =>
    change Conv (calibrate false t) (numeral 1) ↔ Conv t (numeral 0)
    rw [← recognize,← recognize]
    change up (observe t) = some 1 ↔ observe t = some 0
    cases observe t <;> simp [up]

def factor (r : HOM.Row ts) : Tm [New (arrows ts)] C :=
  calibrate r.target (row (HOM.Surface.left r))

def product : List (HOM.Row ts) → Tm [New (arrows ts)] C
  | [] => one
  | r :: rs => join (factor r) (product rs)

theorem factors (rs : List (HOM.Row ts)) (w : Tm [] (New (arrows ts))) :
    Conv (sub (push w empty) (product rs)) one ↔
      ∀ r ∈ rs, Conv (sub (push w empty) (row (HOM.Surface.left r))) (numeral r.target.toNat) := by
  induction rs with
  | nil => exact ⟨(fun _ _ k => nomatch k),fun _ => .refl _⟩
  | cons r rs ih =>
    change Conv (join (sub (push w empty) (factor r)) (sub (push w empty) (product rs))) one ↔ _
    rw [join_one,ih,factor,calibrate_sub,calibrate_one,List.forall_mem_cons]

end Matching.Fixed
