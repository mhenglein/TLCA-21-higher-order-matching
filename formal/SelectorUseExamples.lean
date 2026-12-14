import SelectorUseTests
import RepeatHeadChecks
import Reentry

namespace Matching.SelectorUse

open Matching.Examples Counting
open Visit (size)

/-- F has three inputs. Two repetitions occur below its first
and second inputs, and a third below its last input of sort B. -/
abbrev B := Ty.atom 1
abbrev F := A ⇒ A ⇒ B ⇒ A

def useF (x y : Tm [F] A) (z : Tm [F] B) : Tm [F] A := .app (.app (.app (.var .vz) x) y) z
def node := useF (.con 1) (.con 2) (.con 3)
def mixed := useF node node (.app (.con 4 : Tm [F] (A ⇒ B)) node)

theorem different : Long mixed ∧ count mixed = 3 ∧ RepeatHead.count mixed = 0 := by
  have l : Long node := .base (.app (.app (.app (.var _) (.base (.con _))) (.base (.con _)))
    (.base (.con _)))
  exact ⟨.base (.app (.app (.app (.var _) l) l) (.base (.app (.con _) l))),rfl,rfl⟩

def first : Tm [] F := .lam (.lam (.lam (.var (.vs (.vs .vz)))))
def second : Tm [] F := .lam (.lam (.lam (.var (.vs .vz))))

def reduced := useF (.con 1) (.con 2) (.app (.con 4 : Tm [F] (A ⇒ B)) (.con 0))

theorem projections :
    Conv (sub (push first empty) mixed) (sub (push first empty) reduced) ∧
    Conv (sub (push second empty) mixed) (sub (push second empty) reduced) ∧
    size reduced + 3 ≤ size mixed :=
  ⟨conv_iff.mpr rfl,conv_iff.mpr rfl,by decide⟩

theorem unary :
    count RepeatHead.shadow = 1 ∧ count RepeatHead.separate = 0 ∧
    count RepeatHead.interleaved = 3 := ⟨rfl,rfl,rfl⟩

theorem reentry (σ : Candidate Demand.Reentry.problem)
    (h : RepeatHead.Smallest Demand.Reentry.problem σ) :
    RepeatHead.total count σ = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (whole h))

end Matching.SelectorUse
