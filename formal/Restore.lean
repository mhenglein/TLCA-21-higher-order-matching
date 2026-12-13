import Relabel
import Shortcuts

/-! Check reconstruction on the open left side. This gives one
    substitution, even when a variable occurs in several calls. -/
namespace Matching.Restore

open Relabel
variable {P Q : Problem} {F : Image} {k : Nat} {b : Bool}

/-- The two equations can have different contexts and result types. -/
def works (P Q : Problem) (h : Tm [] (Q.result ⇒ P.result))
    (ρ : Sub P.unknowns Q.unknowns) : Bool :=
  check (sub ρ P.lhs) (.app (sub empty h) Q.lhs) &&
  check (.app h Q.rhs) P.rhs

theorem backward {h : Tm [] (Q.result ⇒ P.result)} {ρ : Sub P.unknowns Q.unknowns}
    (e : works P Q h ρ = true) (s : Solvable Q) : Solvable P := by
  obtain ⟨τ,m⟩ := s
  obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp e
  have z := (check_iff.mp l).subst τ
  rw [sub_sub,sub,Focus.sub_closed] at z
  exact ⟨_,z.trans ((Conv.app (.refl _) m).trans (check_iff.mp r))⟩

def covered (P : Problem) (F : Image) (h : Tm [] (P.result ⇒ P.result))
    (ρ : Sub P.unknowns P.unknowns) :=
  works P (act F P) h ρ && Cellular.shells (act F P)

theorem equivalent {h : Tm [] (P.result ⇒ P.result)} {ρ : Sub P.unknowns P.unknowns}
    (e : works P (act F P) h ρ = true) : Solvable P ↔ Solvable (act F P) :=
  ⟨forward F,backward e⟩

theorem decision {h : Tm [] (P.result ⇒ P.result)} {ρ : Sub P.unknowns P.unknowns}
    (e : covered P F h ρ = true) : Cellular.solve (act F P) = true ↔ Solvable P := by
  obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp e
  exact (Cellular.solve_iff r).trans (equivalent l).symm

/-- Any failed projection rules out a match. A successful projection
    needs a checked reconstruction before it can give a positive answer. -/
def attempt (P : Problem) (F : Image) (h : Tm [] (P.result ⇒ P.result))
    (ρ : Sub P.unknowns P.unknowns) (k : Nat) :=
  match Cellular.test (act F P) k with
  | some false => some false
  | some true => if works P (act F P) h ρ then some true else none
  | none => none

theorem sound {h : Tm [] (P.result ⇒ P.result)} {ρ : Sub P.unknowns P.unknowns}
    (e : attempt P F h ρ k = some b) : b = true ↔ Solvable P := by
  unfold attempt at e
  split at e
  · next m =>
    cases e
    exact iff_of_false Bool.false_ne_true fun s =>
      Bool.false_ne_true ((Cellular.result m).mpr (forward F s))
  · next m =>
    split at e
    · next q =>
      cases e
      exact iff_of_true rfl (backward q ((Cellular.result m).mp rfl))
    · cases e
  · cases e

theorem total {h : Tm [] (P.result ⇒ P.result)} {ρ : Sub P.unknowns P.unknowns}
    (e : covered P F h ρ = true) (k : Nat) :
    ∃ b, attempt P F h ρ k = some b ∧ (b = true ↔ Solvable P) := by
  obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp e
  obtain ⟨b,q,t⟩ := Cellular.stops r k
  refine ⟨b,?_,t.trans (equivalent l).symm⟩
  unfold attempt
  rw [q]
  cases b <;> simp [l]

end Matching.Restore
