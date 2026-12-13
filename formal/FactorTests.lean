import LastAtom
import ProjectExamples

/-! A positive universal reduction at every order, a concrete
    counterexample when the symbol is not fresh, and an obstruction
    for every choice of abstracted constants. -/
namespace Matching.Parameter
open Examples
variable {K : Sig} {i : Nat} {c : Ty}

/-- The failed universal test produces one specific closed argument,
    even if there are no constants to abstract. -/
theorem counter {r : Tm [] (.atom i ⇒ c)} (h : decideAll K r = false) :
    Avoid K (abstractAll K r) ∧ Solvable (Factor.task (abstractAll K r) r) ∧
    ¬ Solvable (Factor.decoder (abstractAll K r)) := by
  refine ⟨avoids K r,(preserving K (avoids K r) r).mpr ?_,fun p =>
    Bool.false_ne_true (h.symm.trans ((Probe.inverse_iff _).mpr p))⟩
  apply (through _ _).mpr
  refine ⟨ident _ [],sufficient ?_⟩
  funext x
  rw [evaluates]; rfl

def key (i n : Nat) : Key := (.atom i ⇒ .atom i,n)
def unary (i n : Nat) : Tm [] (.atom i ⇒ .atom i) := .con n
def decode (i : Nat) : Tm [] (((.atom i ⇒ .atom i) ⇒ .atom i) ⇒ .atom i) :=
  .lam (.app (.var .vz) (ident _ _))

theorem free (i n : Nat) : decideAll [key i n] (unary i n) = true := by
  apply (Probe.inverse_iff _).mpr
  apply (Factor.decoded _).mpr
  refine ⟨decode i,conv_iff.mpr ?_⟩
  simp only [abstractAll,abstractOne,unary,key,insert,↓reduceDIte,↓reduceIte]
  rfl

theorem occupied (i n : Nat) : decideAll [] (unary i n) = false := by
  apply Bool.eq_false_iff.mpr
  intro p
  have s := (criterion [] (unary i n)).mpr ((decision _ _).mp p)
  exact Switch.needed s (fun _ l => l)

theorem factors (i n : Nat) (b : Ty) :
    Solvable (Factor.task (.var (.vz : Var [.atom i ⇒ b] (.atom i ⇒ b))) (unary i n)) ↔
      b.result = i :=
  LastAtom.exact_factor (free i n) b

theorem blocked (K : Sig) : decideAll K Middle.target = false := by
  apply Bool.eq_false_iff.mpr
  intro p
  obtain ⟨F,_,h⟩ := (exact_image _).mp ((test_iff K Middle.target).mp p)
  exact Middle.no_decoder F h

theorem avoided (K : Sig) :
    Avoid K (abstractAll K Middle.target) ∧
    Solvable (Factor.task (abstractAll K Middle.target) Middle.target) ∧
    ¬ Solvable (Factor.decoder (abstractAll K Middle.target)) :=
  counter (blocked K)

/-- The original factorization can assign C to the open map and use
    the identity afterwards. Keeping that same assignment cannot give
    a left inverse, although the open identity task itself is solvable. -/
theorem changes (i n : Nat) :
    Solvable (Factor.task (unary i n) (unary i n)) ∧
    ¬ Solvable (Factor.decoder (unary i n)) ∧
    Solvable (Factor.task (.var (.vz : Var [.atom i ⇒ .atom i] (.atom i ⇒ .atom i)))
      (ident (.atom i) [])) := by
  have h := counter (occupied i n)
  exact ⟨h.2.1,h.2.2,(retract_iff _ _).mp (self _)⟩

theorem closed_pair :
    answer? (ident A []) (unary 0 1) = some true ∧
    answer? (unary 0 2) (unary 0 1) = some false ∧
    answer? (unary 0 1) (unary 0 1) = none := by decide

theorem binary_pair :
    answer? (ident A []) Middle.target = none ∧
    answer? (.lam (Middle.fork (.con 0) (Middle.fork (.con 0)
      (Middle.fork (.var .vz) (.con 0))))) Middle.target = none := by decide

end Matching.Parameter
