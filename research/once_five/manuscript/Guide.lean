import PrintedOrder
import FixedAll
import Fourth

/-! Companion checks for the matching guide.

The one-occurrence solver uses a count in the long normal form. The
fixed-target reductions make two promises, one for the input and one
for that normal form. Use the reductions' exact predicates on both
sides of each threshold. The unknown's type may vary at fixed order.

The negative parts use Takeshi Tsukada's reduction through the
fixed-target constructions. The positive parts use the local fourth-order
solver and the single-occurrence solver through order six.
-/

namespace Matching.Guide

open Fixed.Functional
open Fixed.Functional.Child (OnceAt J)
open MachineDiagonal (Program)
open Adversary.Powers (numeral)
variable {S : Ty} {u : Tm [] S}

/-- The two algorithms apply to the same input predicates as the
reductions, at any target order. -/
def Decisions (u : Tm [] S) :=
  (∀ n ≤ 4, ∀ P, Restricted u n P → (solveFourth P = true ↔ Solvable P)) ∧
  (∀ n ≤ 6, ∀ P, OnceAt u n P → (OnceSix.Rigid.solve P = true ↔ Solvable P))

theorem decisions (u : Tm [] S) : Decisions u := by
  constructor
  · rintro n hn P ⟨⟨T,e,_,o⟩,_⟩
    apply solveFourth_iff
    intro a i
    rw [e] at i
    have k : a = T := List.mem_singleton.mp i
    rw [k,o]
    exact hn
  · rintro n hn P ⟨⟨⟨T,e,_,o⟩,_⟩,_,count⟩
    apply OnceSix.Rigid.solve_iff
    exact ⟨⟨T,e,Nat.le_trans (Nat.le_of_eq o) hn⟩,
      (OnceSix.Boundary.same_count _).trans count⟩

def Limits (u : Tm [] S) (m n : Nat) :=
  (∀ d : Program, ¬ ∀ P, Restricted u m P → Scan.Answers d P) ∧
  (∀ d : Program, ¬ ∀ P, OnceAt u n P → Scan.Answers d P)

/-- First undecidable order five with unrestricted occurrences and
seven with exactly one occurrence before and after normalization. -/
def Sharp (u : Tm [] S) := Decisions u ∧ Limits u 5 7

theorem pair (a : Hard (Restricted u 5) ∧ Hard (OnceAt u 7)) : Sharp u :=
  ⟨decisions u,a.1.machine,a.2.machine⟩

/-- For every pure one-atom target through order three, both cases
are decidable at every order or have the stated sharp thresholds. -/
theorem table (p : Fixed.Uses [] u) (h : S.order ≤ 3) :
    (Cellular.terminal (nf u) = true ∧ Easy u) ∨
    (Cellular.terminal (nf u) = false ∧ Sharp u) := by
  rcases classify u p h with a|⟨b,c⟩
  · exact .inl a
  · exact .inr ⟨b,pair c⟩

theorem open_argument (p : Fixed.Uses [] u) (h : localArgs 0 (nf u) = false) :
    Sharp u := pair (hard_edge p h)

open Scan (O)

def binary : Tm [] ((O ⇒ O ⇒ O) ⇒ O ⇒ O ⇒ O) :=
  .lam (.lam (.lam (.app (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))) (.var .vz))))

/-- The five rows, including the redex and the short identity. -/
theorem rows : Easy (numeral 0) ∧ Easy erased ∧ Sharp Fixed.identity ∧
    (∀ n, Sharp (numeral (n+1))) ∧ Sharp binary :=
  ⟨zero,erased_easy,pair Fixed.Functional.eta,fun n => pair (positive n),
    open_argument (by simp [binary,Fixed.Uses,Scan.One,O]) rfl⟩

/-- For J these checks leave the intervening orders five and seven
unresolved. No equivalence with the open-argument case is assumed. -/
theorem closed_example : Decisions J ∧ Limits J 6 8 :=
  ⟨decisions J,identity_child.machine,single_identity_child.machine⟩

end Matching.Guide

/- Exact terms of section 6.1. Replacing f by I gives a negative control. -/
namespace Matching.PaperExample
open OnceFive (root count)
open OnceFive.Tests (O U C one top)
open OnceSix.Tests (R K A T)

def argument {Γ : Ctx} (live : Bool) : Tm (O :: U :: Γ) A :=
  .lam (.app (.app (.var .vz)
    (.lam (.app (if live then .var (.vs (.vs (.vs .vz))) else .lam (.var .vz))
      (.app (.var .vz) (.var (.vs (.vs .vz)))))))
    (.lam (.var (.vs (.vs .vz)))))

def input (live : Bool) : Tm [T] C :=
  .lam (.lam (.app (.var (.vs (.vs .vz))) (argument live)))
def problem (live : Bool) : Problem := ⟨[T],C,input live,one⟩

def witness : Tm [] T :=
  .lam (.app (.var .vz)
    (.lam (.lam (.app (.var (.vs .vz)) (.lam
      (.app (.var (.vs (.vs (.vs .vz))))
        (.lam (.lam (.app (.var (.vs (.vs (.vs .vz)))) (.lam (.var .vz)))))))))))

theorem computes : Solves (problem true) (root witness) := conv_iff.mpr rfl

theorem scope : T.order = 6 ∧ A.order = 5 ∧ K.order = 4 ∧ R.order = 3 ∧
    top (input true) = 6 ∧ top one = 3 ∧ top witness = 6 ∧
    count (code (input true)) = 1 ∧ count (nf (input true)) = 1 ∧
    symbols (input true) = [] ∧ symbols witness = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem noMatch : ¬ Solvable (problem false) := by
  rintro ⟨σ,e⟩
  change Conv (sub σ (input false)) one at e
  have h := e.semantic (fun a _ => OnceFive.Tests.zero a) (fun i => nomatch i)
  erw [eval_sub (D := fun _ => Nat)] at h
  have p := congrFun (congrFun h (fun _ => (0 : Nat))) (0 : Nat)
  have q := congrFun (congrFun h (fun _ => (1 : Nat))) (0 : Nat)
  exact Nat.zero_ne_one (p.symm.trans q)

end Matching.PaperExample
