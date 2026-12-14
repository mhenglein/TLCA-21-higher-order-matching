import FixedPurify

/-! An executable decision procedure for agreement at Church zero.
The two free points of a successful separator become 0 and 1 before
we remove the auxiliary constants and types. -/
namespace Matching.Fixed.Observation

open Scan (N O D P)
open HOM.PCP (Input Solution)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty}
open Scan (One)
open Adversary.Powers (numeral)
open Adversary.Powers (power Counts dark up observe recognize eval_numeral)
open Scan (GT mono forget recover Same)
open Adversary (Row HasBody decideLeaves leaves_iff)

def pins : Sub [S,O,O] [S] :=
  push (.var .vz) (push base (push (.app succ base) empty))

def measure (t : Tm [S,O,O] O) : Tm [] (S ⇒ O) := .lam (sub pins t)

def points : Assignment N Env2 :=
  extend (D := N) (a := O) (0 : Nat) (extend (D := N) (a := O) (1 : Nat) Scan.Empty)

theorem measure_eval (f : Tm [] S) (t : Tm [S,O,O] O) :
    scanValue (measure t) (scanValue f) = eval Scan.constants points (sub (give f) t) := by
  change eval Scan.constants (extend (a := S) (scanValue f) Scan.Empty) (sub pins t) = _
  rw [eval_sub,eval_sub]
  congr 1
  funext _ i
  cases i with
  | vz =>
    change scanValue f = eval Scan.constants points (sub empty f)
    rw [eval_sub]
    have y : (fun {b} (j : Var [] b) => eval Scan.constants points (empty j)) =
        @Scan.Empty := by funext _ j; cases j
    rw [y]
  | vs i =>
    cases i with
    | vz => rfl
    | vs j =>
      cases j with
      | vz => rfl
      | vs j => cases j

theorem to_context {f g : Tm [] S} (p : Uses [] f) (q : Uses [] g)
    (h : separatesZero f g = true) : Detects 0 f g := by
  obtain ⟨t,l,r⟩ := (separates_iff _ _).mp h
  obtain ⟨z,b,v⟩ := purify_all (use_type p) (measure t)
  have a : count (.app z f) = 0 :=
    (v f p).trans ((measure_eval f t).trans (l.semantic Scan.constants points))
  have c : count (.app z g) = 1 :=
    (v g q).trans ((measure_eval g t).trans (r.semantic Scan.constants points))
  exact ⟨z,b,(matches_iff (.app z f) ⟨b,p⟩ _).mpr a,fun u =>
    Nat.zero_ne_one (((matches_iff (.app z g) ⟨b,q⟩ _).mp u).symm.trans c)⟩

theorem separates_zero {f g : Tm [] S} (p : Uses [] f) (q : Uses [] g) :
    separatesZero f g = true ↔ Detects 0 f g :=
  ⟨to_context p q,from_context q⟩

def agreeZero (f g : Tm [] S) : Bool := !(separatesZero f g || separatesZero g f)

theorem zero {f g : Tm [] S} (p : Uses [] f) (q : Uses [] g) :
    agreeZero f g = true ↔ EqAt 0 f g := by
  rw [eqAt_iff,← separates_zero p q,← separates_zero q p]
  simp [agreeZero]

end Matching.Fixed.Observation
