import FixedObserve

/-! Equate all natural values strictly above a chosen threshold.
Pointwise tests on closed arguments suffice even for nested contexts. -/
namespace Matching.Fixed.Observation

open Scan (N O D P)
open HOM.PCP (Input Solution)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty}
open Scan (One)
open Adversary.Powers (numeral)
open Adversary.Powers (power Counts dark up observe recognize eval_numeral)

def cut (n : Nat) : Test where
  r i j := i = j ∨ (n < i ∧ n < j)
  refl _ := .inl rfl
  trans := by
    intro i j k a b
    rcases a with rfl|⟨l,_⟩
    · exact b
    rcases b with rfl|⟨_,r⟩
    · exact .inr ⟨l,by assumption⟩
    · exact .inr ⟨l,r⟩
  succ := by
    intro i j a
    rcases a with rfl|⟨l,r⟩
    · exact .inl rfl
    · exact .inr ⟨by omega,by omega⟩

theorem trans (R : Test) (f : Tm [] S) {x z : Val N S}
    (a : Rel R S x (value f)) (b : Rel R S (value f) z) : Rel R S x z := by
  induction S with
  | atom => exact R.trans a b
  | arr _ _ _ ih =>
    intro u v e
    exact ih (.app f v) (a u v e) (b v v (relation_self R v))

theorem pointwise (R : Test) (f g : Tm [] (S ⇒ T))
    (h : ∀ x : Tm [] S, Rel R T (value (.app f x)) (value (.app g x))) :
    Rel R (S ⇒ T) (value f) (value g) :=
  fun x y a => trans R (.app f y) (relation_self R f x y a) (h y)

theorem same_result {n : Nat} {f g : Tm [] S} (p : Uses [] f) (q : Uses [] g)
    (r : Rel (cut n) S (value f) (value g)) : EqAt n f g := by
  intro z ok
  rw [matches_iff (.app z f) ⟨ok,p⟩,matches_iff (.app z g) ⟨ok,q⟩]
  have h : count (.app z f) = count (.app z g) ∨
      (n < count (.app z f) ∧ n < count (.app z g)) :=
    relation_self (cut n) z f g r succ succ (relation_self _ succ)
      base base (relation_self _ base)
  omega

theorem unary_shape (f : Tm [] D) :
    (∃ d : Nat, value f = fun x : Nat => x + d) ∨
    (∃ d : Nat, value f = fun _ : Nat => d) := by
  obtain ⟨k,m,l,h,_⟩ := tracks_term f (fun _ _ => Scan.Empty) Adversary.Powers.nil
    (fun i => nomatch i) _ _ tracks_input
  cases l with
  | false =>
    right
    refine ⟨k,?_⟩
    apply funext
    intro i
    exact (h 0 i).trans (by simp)
  | true =>
    left
    refine ⟨k,?_⟩
    apply funext
    intro i
    exact (h 0 i).trans (by simp; exact Nat.add_comm k i)

end Matching.Fixed.Observation
