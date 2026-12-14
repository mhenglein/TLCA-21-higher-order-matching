import FixedAbstract

/-! Compare an abstracted row to its source evaluation. We use the
lemma first with a counter that detects every foreign symbol and then
with the natural-number semantics of the checked scan transfer. -/
namespace Matching.Fixed

open Scan (GT GV GTm mono O D N)
open TypedSpines (arrows)
variable {a b : GT} {g d : List GT} {Γ Δ : Ctx} {ts : List GT}
open Adversary.Trim (C one)
open Adversary.Powers (numeral)
open GroundConversion (ev emptyEnv)
variable {K : Nat → Type}

def Link (R : K 0 → Nat → Prop) : (a : GT) → Val K (mono a) → GroundConversion.Val a → Prop
  | .o, x, y => R x y
  | .arr b c, u, v => ∀ x y, Link R b x y → Link R c (u x) (v y)

abbrev uTy : GT := .arr .o .o

theorem abstract_link (R : K 0 → Nat → Prop) (W : Constants K)
    (t : GTm g a) (x : Var Γ O) (f : Var Γ D) (ρ : Vars g Γ)
    (z : Assignment K Γ) (e : GroundConversion.Env g)
    (hx : R (z x) 0) (hf : Link R uTy (z f) Nat.succ)
    (h : ∀ {b} (j : GV g b), Link R b (z (ρ j)) (e j)) :
    Link R a (eval W z (abstractAt t x f ρ)) (ev t e) := by
  induction t generalizing Γ with
  | var i => exact h i
  | a => exact hx
  | c => exact hf
  | app _ _ l r => exact l x f ρ z e hx hf h _ _ (r x f ρ z e hx hf h)
  | @lam b g c t ih =>
    intro v w p
    apply ih (.vs x) (.vs f) (lift ρ) (extend v z) (GroundConversion.ext w e) hx hf
    intro _ i
    cases i with
    | z => exact p
    | s j => exact h j

theorem witness_link (R : K 0 → Nat → Prop) (W : Constants K)
    (v : GTm [] a) (z : Assignment K []) (u : K 0 → K 0) (b : K 0)
    (h : R b 0) (k : Link R uTy u Nat.succ) :
    Link R a (eval W z (witness v) u b) (ev v emptyEnv) :=
  abstract_link R W v .vz (.vs .vz) (fun i => nomatch i)
    (extend (a := O) b (extend (a := D) u z)) emptyEnv h k (fun i => nomatch i)

theorem row_link (R : K 0 → Nat → Prop) (W : Constants K) (z : Assignment K [])
    (t : GTm [a] .o) (v : GTm [] a) (w : Tm [] (New a)) (u : K 0 → K 0) (b : K 0)
    (h : R b 0) (k : Link R uTy u Nat.succ)
    (e : Link R a (eval W z w u b) (ev v emptyEnv)) :
    R (eval W z (sub (push w empty) (row t)) u b)
      (ev t (GroundConversion.ext (ev v emptyEnv) emptyEnv)) := by
  rw [eval_sub]
  let outer : Assignment K [New a] := fun i => eval W z (push w empty i)
  let inner : Assignment K [mono a,O,D,New a] := extend (a := mono a) (eval W z w u b)
    (extend (a := O) b (extend (a := D) u outer))
  apply abstract_link R W t (.vs .vz) (.vs (.vs .vz))
    (lift (g := []) (fun i => nomatch i)) inner _ h k
  intro _ j
  cases j with
  | z => exact e
  | s j => cases j

theorem same_iff (a : GT) (x : Val N (mono a)) (y : GroundConversion.Val a) :
    Link (K := N) Eq a x y ↔ Scan.Same (mono a) a x y := by
  induction a with
  | o => exact Iff.rfl
  | arr b c l r =>
    simp only [Link,mono,Scan.Same,l,r]

end Matching.Fixed
