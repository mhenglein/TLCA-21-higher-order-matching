import FixedBranchPrint

/-! # Every closed pure target over one atom

The shape test is on the beta-normal, eta-long form, including
the arguments revealed by eta expansion. Order starts at one.
The bounds are on the unknown, whose arity may grow. -/
namespace Matching.Fixed.Functional
open Adversary
open Child (OnceAt J)
open MachineDiagonal (Program)
open HOM.Computability (Eval)
open HOM.Computability.Printing (bitsCode)
variable {S : Ty} {u : Tm [] S}

theorem identity_child : Hard (Restricted J 6) := by
  refine ⟨Branch.equation,Branch.print_equation,?_⟩
  intro i
  obtain ⟨a,b,c⟩ := Branch.valid i
  exact ⟨⟨⟨_,rfl,a,b⟩,rfl,HEq.rfl,c,⟨unary_ok,atom_ok⟩,⟨unary_ok,atom_ok⟩,atom_ok,atom_ok⟩,
    Branch.correct i,Branch.pure i⟩

theorem hard_closed (p : Uses [] u) (e : localArgs 0 (nf u) = true)
    (h : Cellular.terminal (nf u) = false) :
    Hard (Restricted u 6) ∧ Hard (OnceAt u 8) := by
  obtain ⟨g⟩ := Child.closed_child u p e h
  exact g.transfer p Branch.lhs Branch.input_type Branch.print_lhs
    Branch.valid Branch.correct Branch.pure

theorem single_identity_child : Hard (OnceAt J 8) :=
  (hard_closed (u := J)
    ⟨⟨unary_ok,atom_ok⟩,⟨unary_ok,atom_ok⟩,atom_ok,atom_ok⟩ rfl rfl).2

/-- An upper bound from the two constructions. No minimality claim. -/
def bound (u : Tm [] S) := if localArgs 0 (nf u) then 6 else 5

theorem hard_all (p : Uses [] u) (h : Cellular.terminal (nf u) = false) :
    Hard (Restricted u (bound u)) ∧ Hard (OnceAt u (bound u + 2)) := by
  unfold bound
  cases e : localArgs 0 (nf u) with
  | false => exact hard_edge p e
  | true => exact hard_closed p e h

/-- Decide every instance if the body is a variable. Otherwise
reduce binary PCP with a single unknown and a fixed pure target,
also with exactly one occurrence before and after normalization. -/
theorem classify_all (u : Tm [] S) (p : Uses [] u) :
    (Cellular.terminal (nf u) = true ∧ Easy u) ∨
    (Cellular.terminal (nf u) = false ∧ Hard (Restricted u (bound u)) ∧
      Hard (OnceAt u (bound u + 2))) := by
  cases h : Cellular.terminal (nf u) with
  | true => exact .inl ⟨rfl,easy h⟩
  | false => exact .inr ⟨rfl,hard_all p h⟩

theorem all_machine (p : Uses [] u) (h : Cellular.terminal (nf u) = false) (d : Program) :
    (¬ ∀ P, Restricted u (bound u) P → Scan.Answers d P) ∧
    (¬ ∀ P, OnceAt u (bound u + 2) P → Scan.Answers d P) :=
  ⟨(hard_all p h).1.machine d,(hard_all p h).2.machine d⟩

theorem all_negative (p : Uses [] u) (h : Cellular.terminal (nf u) = false) (d : Algorithm) :
    (¬ ∀ P, Restricted u (bound u) P →
      ((∃ y, Eval d (bitsCode (Scan.bits P)) y) ↔ ¬ Solvable P)) ∧
    (¬ ∀ P, OnceAt u (bound u + 2) P →
      ((∃ y, Eval d (bitsCode (Scan.bits P)) y) ↔ ¬ Solvable P)) :=
  ⟨(hard_all p h).1.negative d,(hard_all p h).2.negative d⟩


open Scan (O)

abbrev Pick := O ⇒ O ⇒ O

/-- Two closed children selecting different inputs. -/
def two_children : Tm [] ((Pick ⇒ Pick ⇒ O) ⇒ O) :=
  .lam (.app (.app (.var .vz) (.lam (.lam (.var (.vs .vz))))) (.lam (.lam (.var .vz))))

theorem two_children_hard :
    Hard (Restricted two_children 6) ∧ Hard (OnceAt two_children 8) :=
  hard_closed (by simp [two_children,Pick,Uses,Scan.One,Scan.O]) rfl rfl

theorem deep_hard :
    Hard (Restricted Child.deep 6) ∧ Hard (OnceAt Child.deep 8) :=
  hard_closed (by simp [Child.deep,Child.P,Child.H,Scan.D,Uses,Scan.One,Scan.O]) rfl rfl

end Matching.Fixed.Functional
