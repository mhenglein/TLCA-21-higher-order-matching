import Mixed

namespace Matching.AtomPath
open Ground Visibility

theorem arity_zero {r : Nat → Nat} (a : Ty)
    (h : arity (countFunctions r) a = 0) : a.order ≤ 2 := by
  induction a with
  | atom => exact Nat.le_succ _
  | arr a b _ ih =>
    simp only [arity,countFunctions,Nat.add_eq_zero_iff] at h
    have z : a.order ≤ 1 := by
      cases a with
      | atom => exact Nat.le_refl _
      | arr => cases h.2
    exact Nat.max_le.mpr ⟨Nat.succ_le_succ z,ih h.1⟩

theorem ranked {r : Nat → Nat} (a : Ty) (q : Bool)
    (h : allowed (countFunctions r) q a) : passes q a = true := by
  induction a generalizing q with
  | atom => rfl
  | arr a b ha hb =>
    cases q with
    | true => simp only [passes,ha false h.1,hb true h.2,Bool.and_self]
    | false =>
      simp only [passes,ha true h.2.1,hb false h.2.2,Bool.and_true,Bool.or_eq_true,
        decide_eq_true_eq]
      by_cases p : a.result = b.result
      · left
        apply arity_zero (r := r)
        have z : arity (countFunctions r) a + r a.result ≤ r b.result := h.1
        rw [p] at z
        omega
      · exact Or.inr p

theorem of_rank {P : Problem} {r : Nat → Nat} (h : FunctionRank P r) :
    sorted P = true := List.all_eq_true.mpr (fun a m => ranked a true (h a m))

theorem of_fourth {P : Problem} (h : ∀ a ∈ P.unknowns, a.order ≤ 4) :
    sorted P = true :=
  of_rank (r := fun _ => 0) (fun a m => (fourth_rank a).1 (h a m))

open Examples

abbrev ToA := ((A ⇒ A) ⇒ B) ⇒ A
abbrev ToB := ((A ⇒ A) ⇒ A) ⇒ B
abbrev Cycle := ToA ⇒ ToB ⇒ A

/-- λf g. f (λu. g (λv. d_A)). -/
def roundtrip : Tm [] Cycle :=
  .lam (.lam (.app (.var (.vs .vz))
    (.lam (.app (.var (.vs .vz)) (.lam (.con 2))))))

def cyclic : Problem := ⟨[Cycle],Cycle,.var .vz,roundtrip⟩

theorem cycle_outside (r : Nat → Nat) : ¬ FunctionRank cyclic r := by
  intro h
  have k : allowed (countFunctions r) true Cycle := h _ List.mem_cons_self
  have x : 1 + r 1 ≤ r 0 := k.1.1
  have y : 1 + r 0 ≤ r 1 := k.2.1.1
  omega

theorem cycle_inside : Cycle.order = 5 ∧ sorted cyclic = true ∧
    fuel cyclic = 3 ∧ solveSorted cyclic = true := by
  refine ⟨rfl,by decide,by decide,(solveSorted_iff (by decide)).mpr ?_⟩
  exact ⟨push roundtrip empty,Conv.refl _⟩

theorem same_sort_limit : sorted fifthProblem = false ∧ Solvable fifthProblem :=
  ⟨by decide,fifth_yes.2⟩

end Matching.AtomPath
