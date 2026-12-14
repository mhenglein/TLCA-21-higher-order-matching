import FixedObserveBits
import AdvRows

/-! To recognize zero, give an iterator a constant step and two
distinct starting variables. The two desired answers are just leaves. -/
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

abbrev Env2 := [O,O]

def give (f : Tm [] S) : Sub [S,O,O] Env2 :=
  push (sub empty f) vars

def leftVar : Tm Env2 O := .var .vz
def rightVar : Tm Env2 O := .var (.vs .vz)

def rows (f g : Tm [] S) : List (Row [S,O,O] 0) :=
  [⟨give f,leftVar⟩,⟨give g,rightVar⟩]

def separatesZero (f g : Tm [] S) := decideLeaves (rows f g)

theorem separates_iff (f g : Tm [] S) : separatesZero f g = true ↔
    ∃ t : Tm [S,O,O] O, Conv (sub (give f) t) leftVar ∧ Conv (sub (give g) t) rightVar := by
  rw [separatesZero,leaves_iff _ (by rfl)]
  simp [HasBody,rows,Adversary.Row.pass]

def observed (z : Tm [] (S ⇒ C)) : Tm [S,O,O] O :=
  .app (.app (.app (sub empty z) (.var .vz))
    (.lam (.var (.vs (.vs (.vs .vz)))))) (.var (.vs .vz))

theorem let_step (f : Tm [] S) (z : Tm [] (S ⇒ C)) (n : Nat)
    (q : Conv (.app z f) (numeral n)) :
    Conv (sub (give f) (observed z)) (if n = 0 then leftVar else rightVar) := by
  let k : Tm Env2 D := .lam (.var (.vs (.vs .vz)))
  have eq : sub (give f) (sub empty z) = sub empty z := by
    rw [sub_sub,empty_unique (fun i => sub (give f) (empty i)) empty]
  have t : sub (give f) (observed z) = .app (.app (sub empty (.app z f)) k) leftVar := by
    change Tm.app (Tm.app (Tm.app (sub (give f) (sub empty z)) (sub empty f)) k) leftVar = _
    erw [eq]
    rfl
  rw [t]
  apply (Conv.app (Conv.app (q.subst empty) (.refl k)) (.refl leftVar)).trans
  apply Adversary.by_eval
  intro e
  change eval rigid e (sub empty (numeral n)) (eval rigid e k) (eval rigid e leftVar) = _
  erw [eval_sub,eval_numeral]
  cases n <;> rfl

theorem from_context {f g : Tm [] S} (q : Uses [] g) (a : Detects 0 f g) :
    separatesZero f g = true := by
  obtain ⟨z,h,l,r⟩ := a
  let n := count (.app z g)
  have k := canonical (.app z g) ⟨h,q⟩
  have v : n ≠ 0 := fun e => r (e ▸ (show Conv (.app z g) (numeral n) from k))
  refine (separates_iff _ _).mpr ⟨observed z,let_step _ _ 0 l,?_⟩
  simpa [v] using let_step g z n k

end Matching.Fixed.Observation
