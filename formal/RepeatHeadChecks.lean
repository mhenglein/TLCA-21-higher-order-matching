import RepeatHeadExamples

/-! Arbitrary rigid arguments, shadowing, and the literal four-trial
family. The numerical checks reduce definitions, without a search. -/
namespace Matching.RepeatHead

open Examples (A)
open Counting (D)
open Twin (Params group original Slots)
open Matching.Callback (Matches)

def shadow : Tm [D,A] A :=
  .app (.var .vz) (.app (.con 1 : Tm _ ((D ⇒ A) ⇒ A))
    (.lam (.app (.var .vz) (.app (.var (.vs .vz)) (.var (.vs (.vs .vz)))))))

theorem crosses : Long shadow ∧ count shadow = 1 := by
  constructor
  · exact .base (.app (.var _) (.base (.app (.con _) (.lam
      (.base (.app (.var _) (.base (.app (.var _) (.base (.var _))))))))))
  · rfl

def separate : Tm [D,A] A :=
  let h : Tm [D,A] D := .var .vz
  let x : Tm [D,A] A := .var (.vs .vz)
  let y := Tm.app h x
  .app (.app (.con 1 : Tm _ (A ⇒ A ⇒ A)) y) y

theorem siblings : Long separate ∧ count separate = 0 := by
  constructor
  · exact .base (.app (.app (.con _) (.base (.app (.var _) (.base (.var _)))))
      (.base (.app (.var _) (.base (.var _)))))
  · rfl

theorem alphabet (K : Sig) (z : Slots Γ) (n : Nat) :
    Uses K (Twin.build false (List.replicate n Choice.useBoth) z) := by
  induction n generalizing Γ with
  | zero => exact ⟨trivial,trivial⟩
  | succ n ih =>
    rw [List.replicate_succ,Twin.build]
    exact uses_site z (ih (Twin.below z))

/-- A strict saving by the path edit is possible on the actual
four trials, although no independent selection at y suffices. -/
theorem saving (K : Sig) (n : Nat) :
    ∃ v : Tm Params A, Less K true (original (n+5)) v ∧ Matches group (original (n+5)) v := by
  refine shorten (Twin.long_original _).1 (alphabet K _ _) signals (original_path _) ?_
  rw [group_cost (Twin.solves (n+4))]
  change 7 + 1 < n+5 + 4
  omega

end Matching.RepeatHead
