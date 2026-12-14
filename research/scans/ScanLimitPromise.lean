import ScanLimitParameter

namespace Matching.Scan.Limit

open HOM.PCP (Input reduce Solution)
open HOM.Computability
open HOM.Computability.Alphabet (inputCode)
open HOM.Computability.Printing (bitsCode)

/-- The loop exits if the input gets a short solution or a sound
negative test rejects the table for this same loop. -/
theorem parameter {f : Input → Nat → Bool}
    (h : Effective (pairCode inputCode Data.nat) Data.bit (fun z => f z.1 z.2)) :
    ∃ d : Pr, ∀ p, Solution (table d p) ↔ ¬ (¬ Solution p ∧ ∀ n, f (table d p) n = true) := by
  obtain ⟨g,r⟩ := carry h
  let start : Pr := .pair .input (.constant .nil)
  let d : Pr := .seq start (.loop g advanceCount)
  refine ⟨d,?_⟩
  intro p
  let z := (d.write,p)
  have e : Eval start (codes z) (countState (codes z) 0) := .pair .input .constant
  have guard (n : Nat) : Eval g (countState (codes z) n) (Data.bit (continueAt f z n)) :=
    r (z,n)
  rw [table_iff]
  change (∃ y, Eval (.seq start (.loop g advanceCount)) (codes z) y) ↔ _
  rw [after_eval e,count_iff guard]
  simp only [continueAt,Bool.and_eq_true,Bool.not_eq_true',z,forall_and,no_short_iff]
  rfl

def ReductionWithin (g : Input → Input) (P : Input → Prop) :=
  Effective inputCode inputCode g ∧ ∀ p, P (g p) ∧ (Solution p ↔ Solution (g p))

theorem restrict {f : Input → Nat → Bool}
    (e : Effective (pairCode inputCode Data.nat) Data.bit (fun z => f z.1 z.2))
    (sound : ∀ p, Solution p → ∀ n, f p n = true) :
    ∃ d, ReductionWithin (table d) (fun p => ∀ n, f p n = true) := by
  obtain ⟨d,h⟩ := parameter e
  refine ⟨d,table_eff d,?_⟩
  intro p
  have ok : ∀ n, f (table d p) n = true := by
    intro n
    apply Classical.byContradiction
    intro m
    have z := (h p).mpr (fun a => m (a.2 n))
    exact m (sound _ z n)
  exact ⟨ok,fun y => (h p).mpr fun a => a.1 y,
    fun y => Classical.byContradiction fun v => (h p).mp y ⟨v,ok⟩⟩

theorem promised : ∃ d, ReductionWithin (table d) (fun p => Full (reduce p)) := by
  have ok (p : Input) : (∀ n, square test p n = true) ↔ Full (reduce p) :=
    (square_iff _ _).trans (captures p).symm
  obtain ⟨d,w,y⟩ := restrict (f := square test) (eff_square test eff_test)
    (fun p s => (ok p).mpr (model_sound p s))
  exact ⟨d,w,fun p => ⟨(ok _).mp (y p).1,(y p).2⟩⟩

end Matching.Scan.Limit
