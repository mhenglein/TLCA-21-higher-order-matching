import ScanBoundedSearch

namespace Matching.Scan.Bounded

open HOM.Computability
open HOM.Computability.Printing (Bits bitsCode eff_foldr)

abbrev wordsCode := pairCode bitsCode bitsCode

/-- Compare bits from left to right, remembering the unread suffix
of the second word and whether all tests so far have passed. -/
def scan (s : Bits × Bool) (b : Bool) : Bits × Bool :=
  (s.1.tail,s.2 && !s.1.isEmpty && (s.1.headD false == b))

def finish (s : Bits × Bool) := s.2 && s.1.isEmpty

theorem compare_iff (xs ys : Bits) (k : Bool) :
    finish (xs.foldl scan (ys,k)) = true ↔ k = true ∧ xs = ys := by
  induction xs generalizing ys k with
  | nil => cases ys <;> simp [finish]
  | cons x xs ih =>
    cases ys with
    | nil => simp [scan,ih]
    | cons y ys => cases x <;> cases y <;> simp [scan,ih]

theorem empty_eff : Effective bitsCode Data.bit List.isEmpty := by
  refine ⟨.cond .input (.constant .nil) (.constant .yes),?_⟩
  intro xs
  cases xs with
  | nil => exact .no .input .constant
  | cons => exact .yes .input .constant

theorem head_eff : Effective bitsCode Data.bit (fun bs => bs.headD false) := by
  refine ⟨.left,?_⟩
  intro xs
  cases xs <;> exact .left

theorem rest_eff : Effective bitsCode bitsCode List.tail := by
  refine ⟨.right,?_⟩
  intro xs
  cases xs <;> exact .right

theorem test_eff : Effective wordsCode Data.bit test := by
  let state := pairCode bitsCode Data.bit
  have arg := eff_snd unitCode (pairCode state Data.bit)
  have old := eff_first arg
  have left := eff_first old
  have ok := eff_and (eff_and (eff_second old) (eff_not (eff_comp left empty_eff)))
    (eff_bit_eq (eff_comp left head_eff) (eff_second arg))
  have step := eff_prod (eff_comp left rest_eff) ok
  have start := eff_prod (eff_snd bitsCode bitsCode) (eff_const wordsCode Data.bit true)
  have result := eff_foldl (op := fun _ => scan) unitCode Data.bit state step
    (eff_fst bitsCode bitsCode) start (eff_const _ unitCode ())
  apply eff_congr (eff_and (eff_second result) (eff_comp (eff_first result) empty_eff))
  intro x
  apply Bool.eq_iff_iff.mpr
  exact (compare_iff x.1 x.2 true).trans ((and_iff_right rfl).trans beq_iff_eq.symm)

theorem any_eff : Effective (Data.list wordsCode) Data.bit (fun xs => xs.any test) := by
  have arg := eff_snd unitCode (pairCode Data.bit wordsCode)
  have step := eff_or (eff_comp (eff_second arg) test_eff) (eff_first arg)
  apply eff_congr (eff_foldr (op := fun _ x b => test x || b) unitCode wordsCode Data.bit
    step (eff_id _) (eff_const _ _ false) (eff_const _ unitCode ()))
  intro xs
  induction xs with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun z => test x || z) ih

end Matching.Scan.Bounded
