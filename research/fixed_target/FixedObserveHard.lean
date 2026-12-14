import FixedDistinguish

/-! The observed numeral is a fixed parameter. Every strictly
positive value gives an undecidable contextual equivalence problem. -/
namespace Matching.Fixed.Observation

open Scan (N O D P)
open HOM.PCP (Input Solution)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty}
open Scan (One)
open Adversary.Powers (numeral)
open Adversary.Powers (power Counts dark up observe recognize eval_numeral)

def termAt (n : Nat) (b : Bool) (p : Input) := query n b (Q p)

theorem typed (n : Nat) (b : Bool) (p : Input) : Uses [] (termAt n b p) :=
  query_pure (new_ok _) (product_pure _ _) n b

theorem sixth (p : Input) : (U p ⇒ C).order = 6 := by
  have e : (U p).order = 5 := new_order _
  change max ((U p).order + 1) 3 = 6
  rw [e]
  rfl

theorem contrast (n : Nat) (p : Input) (h : Solution p) :
    ∃ z : Tm [] ((U p ⇒ C) ⇒ C), Uses [] z ∧
      Conv (.app z (termAt n false p)) (numeral n) ∧
      Conv (.app z (termAt n true p)) (numeral (n*2)) := by
  obtain ⟨σ,a,b⟩ := (pure_reduction p).mp h
  have k := (is_one p σ).mp a
  let x : Tm [] (U p) := σ .vz
  have v : Conv (sub (push x empty) (Q p)) one := by
    erw [one_sub (S := U p) σ]
    exact k
  have e := provide_pure (x := x) (new_ok _) (b .vz)
  obtain ⟨l,r⟩ := provide_counts n _ _ v
  exact ⟨provide x,e,(matches_iff (.app (provide x) (termAt n false p))
    ⟨e,typed _ _ _⟩ _).mpr l,(matches_iff (.app (provide x) (termAt n true p))
    ⟨e,typed _ _ _⟩ _).mpr r⟩

theorem indistinct (n : Nat) (u : 0 < n) (p : Input) (h : ¬ Solution p) :
    EqAt n (termAt n false p) (termAt n true p) := by
  apply same_result (typed _ _ _) (typed _ _ _)
  apply equal_query n u (Q p)
  intro x v
  exact h ((Fixed.reduction p).mpr ⟨push x empty,(is_one p _).mpr v⟩)

theorem detects (n : Nat) (u : 0 < n) (p : Input) :
    Solution p ↔ Detects n (termAt n false p) (termAt n true p) := by
  constructor
  · intro h
    obtain ⟨z,v,l,r⟩ := contrast n p h
    refine ⟨z,v,l,fun k => ?_⟩
    have e := r.symm.trans k
    rw [← recognize,Adversary.Powers.numeral_read,Option.some.injEq] at e
    omega
  · rintro ⟨z,v,l,r⟩
    exact Classical.byContradiction (fun h => r ((indistinct n u p h z v).mp l))

theorem observation (n : Nat) (u : 0 < n) (p : Input) :
    Solution p ↔ ¬ EqAt n (termAt n false p) (termAt n true p) := by
  constructor
  · intro h e
    exact ((eqAt_iff _ _ _).mp e).1 ((detects n u p).mp h)
  · exact fun k => Classical.byContradiction (fun h => k (indistinct n u p h))

end Matching.Fixed.Observation
