import ScanLimitDivergeLoop

namespace Matching.Scan.Limit

open HOM.Computability (Data Eval Effective pairCode)
open HOM.Computability.Alphabet (inputCode)
open HOM.Computability.Diagonal (selfCards self_iff effective_cards)
open HOM.PCP (Input reduce Solution)

theorem after_eval {f : HOM.Computability.Code} {x u : Data}
    (h : Eval f x u) (g : HOM.Computability.Code) :
    (∃ y, Eval (.seq f g) x y) ↔ ∃ y, Eval g u y := by
  constructor
  · rintro ⟨y,r⟩
    cases r with
    | seq l t =>
      cases Eval.unique h l
      exact ⟨y,t⟩
  · rintro ⟨y,r⟩
    exact ⟨y,.seq h r⟩

/-- At stage m, continue exactly when all tests with both indices below m pass. -/
theorem model_semidecide (test : Input → Nat → Nat → Bool)
    (eff : Effective (pairCode inputCode (pairCode Data.nat Data.nat)) Data.bit
      (fun z => test z.1 z.2.1 z.2.2))
    (captures : ∀ p, Full (reduce p) ↔ ∀ n k, test p n k = true) :
    ∃ d : HOM.Computability.Code, ∀ p, (∃ y, Eval d (inputCode p) y) ↔ ¬ Full (reduce p) := by
  obtain ⟨g,h⟩ := eff_square test eff
  let start : HOM.Computability.Code := .pair .input (.constant .nil)
  refine ⟨.seq start (.loop g advanceCount),?_⟩
  intro p
  have z : Eval start (inputCode p) (countState (inputCode p) 0) := .pair .input .constant
  have guard (n : Nat) : Eval g (countState (inputCode p) n) (Data.bit (square test p n)) :=
    h (p,n)
  rw [after_eval z,count_iff guard,square_iff,captures]

theorem model_self (test : Input → Nat → Nat → Bool)
    (eff : Effective (pairCode inputCode (pairCode Data.nat Data.nat)) Data.bit
      (fun z => test z.1 z.2.1 z.2.2))
    (captures : ∀ p, Full (reduce p) ↔ ∀ n k, test p n k = true) :
    ∃ d : HOM.Computability.Code, ∀ x, (∃ y, Eval d x y) ↔ ¬ Full (reduce (selfCards x)) := by
  obtain ⟨c,h⟩ := model_semidecide test eff captures
  obtain ⟨f,u⟩ := effective_cards
  exact ⟨.seq f c,fun x => (after_eval (u x) c).trans (h _)⟩

/-- The table encodes halting on the program's own description. A
solution would give a pure witness that passes every test. -/
theorem model_diagonal (d : HOM.Computability.Code)
    (h : ∀ x, (∃ y, Eval d x y) ↔ ¬ Full (reduce (selfCards x))) :
    ¬ Solution (selfCards d.write) ∧ Full (reduce (selfCards d.write)) := by
  have flip := (self_iff d).trans (h d.write)
  have miss : ¬ Solution (selfCards d.write) := fun s => (flip.mp s) (model_sound _ s)
  exact ⟨miss,Classical.byContradiction (fun v => miss (flip.mpr v))⟩

end Matching.Scan.Limit
