import Leaf
import Visits

namespace Matching.Focus.DepthCases
open Examples Counting

abbrev Unary := B ⇒ B
abbrev Box := Unary ⇒ A
abbrev Pair := A ⇒ (B ⇒ A) ⇒ B

def packed : Tm Γ A := .app (.con 6 : Tm _ Box) (ident B Γ)

def join (x : Tm Γ A) (y : Tm (B :: Γ) A) : Tm Γ B :=
  .app (.app (.con 5 : Tm _ Pair) x) (.lam y)

def goal := join (Γ := []) packed packed
def captured := join (Γ := []) packed (.app (.con 6 : Tm _ Box) (.lam (.var (.vs .vz))))

def positive : Tm [Y] B := join
  (.app (.var .vz) Demand.Reentry.back) (.app (.var (.vs .vz)) Demand.Reentry.again)

def negative : Tm [Y] B := join
  (.con 4) (.app (.var (.vs .vz)) Demand.Reentry.again)

theorem depths : atDepth packed 0 ≠ atDepth packed 1 ∧
    can 0 goal = true ∧ pick 0 goal = packed ∧ can 0 captured = false ∧
    Safe 0 B (nf captured) := by
  exact ⟨(by intro h; cases h),rfl,rfl,rfl,rfl⟩

theorem results : answer? (problem positive goal) = some true ∧
    answer? (problem negative goal) = some false := ⟨rfl,rfl⟩

abbrev Triple := A ⇒ (B ⇒ A) ⇒ Unary ⇒ B

def extra (x : Tm Γ A) (y : Tm (B :: Γ) A) (v : Tm Γ Unary) : Tm Γ B :=
  .app (.app (.app (.con 5 : Tm _ Triple) x) (.lam y)) v

def mixed : Problem :=
  problem (extra (Γ := [Unary,Y]) (.app (.var (.vs .vz)) Demand.Reentry.back)
    (.app (.var (.vs (.vs .vz))) Demand.Reentry.again) (.var .vz))
    (extra packed packed (ident B []))

theorem smaller : (residual mixed).unknowns = [Unary] ∧
    AtomPath.sorted mixed = false ∧ AtomPath.sorted (residual mixed) = true ∧
    answer? mixed = some true := by
  have s : AtomPath.sorted (residual mixed) = true := rfl
  obtain ⟨r,e,h⟩ := stop s
  have y : Solvable mixed :=
    ⟨push (ident B []) (push (.lam packed) empty),conv_iff.mpr rfl⟩
  exact ⟨rfl,rfl,s,(h.mpr y) ▸ e⟩

/-- Existence is preserved even when a different answer is forced. -/
def sameInput := problem (.app (.var .vz : Tm [Unary] Unary) (.con 3)) (.con 3)

theorem loses : Solves sameInput (push (ident B []) empty) ∧
    (residual sameInput).unknowns = [] ∧
    (remove sameInput.rhs sameInput.unknowns).replace .vz = (.lam (.con 3) : Tm [] Unary) ∧
    ¬ Conv (ident B []) (.lam (.con 3)) := by
  refine ⟨conv_iff.mpr rfl,rfl,rfl,?_⟩
  intro h
  cases h.same_nf

end Matching.Focus.DepthCases
