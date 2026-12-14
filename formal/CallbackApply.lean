import CallbackReset

namespace Matching.Callback

variable {E : List Nat} {i d k : Nat} {m : Callbacks} {v : Operators}

theorem Tests.straight (h : Tests i d m) (g : Strong E (D i) k v) (e : v none = identity) :
    Paid (applyTo m v) := by
  have b : Sensitive 0 v := by
    have q := g.unary
    rw [e,Shape.score_zero (t := body k identity) rfl] at q
    exact q
  have eq : applyTo m v = fun j => ask (m j) identity := by
    funext j
    cases j with
    | none => exact congrArg (ask _) e
    | some j => exact congrArg (ask _) ((b.constant j).trans e)
  rw [eq]
  exact h.test _ (Nat.le_refl _) _ (real_id _ _)

theorem Tests.under (h : Tests i d m) (p : d ≤ k) (g : Strong E (D i) k v)
    (l : E.length ≤ (trace d (m none)).score) (f : Fixed E m) : Safe E (applyTo m v) := by
  have fixed : Fixed E (applyTo m v) := f.both g.same
    (by intro j x y; simp only [applyTo,x,y])
  refine ⟨fixed,?_⟩
  rcases cases_unary (g.real none) (Nat.le_refl _) with ⟨e,_⟩ | e | r
  · exact h.reset p g e
  · exact h.straight g e
  · exact ⟨E,Nat.le_trans l (proper_score (h.real none) (Nat.le_refl _) (g.real none)
      (Nat.le_refl _) r),fixed⟩

/-- Arbitrary contexts may reenter the input with changing operands.
The single fresh unary experiment bounds every resulting change. -/
theorem Tests.strong (h : Tests i d m) :
    ∃ E : List Nat, E.length ≤ (trace d (m none)).score ∧ Strong E (K i) d m := by
  obtain ⟨E,l,f⟩ := h.of_fresh
  refine ⟨E,l,h.real,?_⟩
  intro n le v g
  exact ⟨fun j => ((h.real j).more le).apply (g.real j),h.under le g l f⟩

theorem Tests.reentry (h : Tests i d m) (t : Tm [K i] a) (c : Bool) :
    Paid (fun j => down a (value c (extendBy (a := K i) (m j) (names c)) t)) := by
  obtain ⟨E,_,s⟩ := h.strong
  have ok : Supports E d (fun j => extendBy (a := K i) (m j) (names c) : Envs [K i]) := by
    intro _ x
    cases x with
    | vz => exact s
    | vs i => cases i
  exact (through ok c t).readable.2

end Matching.Callback
