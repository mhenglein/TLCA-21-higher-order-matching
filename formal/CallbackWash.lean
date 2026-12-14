import CallbackUnary

/-! Paid changes in an evaluation with tagged applications can be
carried to an ordinary evaluation. A visible tag pays for one
additional change of the operator itself. -/
namespace Matching.Callback

variable {v w : Measure} {d i : Nat} {a b : Ty} {x : Family a} {y : Family b}
  {z : Point a} {E : List Nat}

def Mirrors (v w : Measure) := ∀ j, wash (v j) = w j

theorem washed (h : Mirrors v w) (p : Paid v) :
    ∃ L : List Nat, L.length + (v none).1.lit.toNat ≤ (w none).1.score ∧ Fixed L w := by
  obtain ⟨l,b,g⟩ := p
  refine ⟨l,?_,g.map ?_⟩
  · rw [← h none]
    exact Nat.le_trans (Nat.add_le_add_right b _) (Nat.le_of_eq (Shape.wash_score _))
  · intro j q
    rw [← h,← h,q]

theorem pay_tag (h : Mirrors v w) (p : Paid v) (k : Nat) (v' : Measure)
    (z : ∀ j, j ≠ k → v' (some j) = w (some j)) (r : v' none = w none)
    (f : v' (some k) ≠ w none → (v none).1.lit = true ∨
       ∃ l : List Nat, l.length < (w none).1.score ∧ Fixed l w) : Paid v' := by
  obtain ⟨l,b,g⟩ := washed h p
  unfold Paid
  rw [r]
  by_cases e : v' (some k) = w none
  · refine ⟨l,by omega,?_⟩
    intro j m
    by_cases q : j = k
    · subst j; exact e.trans r.symm
    · exact (z j q).trans ((g j m).trans r.symm)
  · have q : ∃ t : List Nat, t.length < (w none).1.score ∧ Fixed t w := by
      rcases f e with m | t
      · rw [m,Bool.toNat_true] at b
        exact ⟨l,b,g⟩
      · exact t
    obtain ⟨t,p,g⟩ := q
    refine ⟨k :: t,p,?_⟩
    intro j m
    exact (z j (fun e => m (List.mem_cons.mpr (.inl e)))).trans
      ((g j (fun e => m (List.mem_cons_of_mem _ e))).trans r.symm)

theorem fixed_edit {v w : Measure} (x : Fixed E w) {k : Nat} (h : k ∈ E)
    (z : ∀ j, j ≠ k → v (some j) = w (some j)) (r : v none = w none) : Fixed E v :=
  fun j e => (z j (fun q => e (q.symm ▸ h))).trans ((x j e).trans r.symm)

end Matching.Callback
