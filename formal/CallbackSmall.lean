import CallbackPath

namespace Matching.Callback

variable {Γ : Ctx} {a : Ty} {M i : Nat} {B : Labels Γ} {A : Sig}

theorem paths (s : Symbols M A) (t : Tm Γ a) (B : Labels Γ)
    (p : InRange M Γ) (g : Uses A t) :
    (Long t → Limited M a → Path A M B t) ∧
    (Head t → Limited M a ∧ Enough A M B t) := by
  induction t with
  | var x =>
    have m := p _ x.mem
    refine ⟨?_,fun _ => ⟨m,Enough.var x m⟩⟩
    intro l _
    cases l; exact Enough.var x m
  | @con Γ a j =>
    have m := s _ j g
    refine ⟨?_,fun _ => ⟨m,Enough.con _ g m⟩⟩
    intro l _
    cases l; exact Enough.con _ g m
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro l u
    cases l with
    | lam l =>
      have f (q : Label (a :: Γ) a) : Path A M (stackL B q) t :=
        (ih _ (range_cons p u.2.1) g).1 l u.2.2
      by_cases e : (a ⇒ b).order ≤ 3
      · obtain ⟨v,w⟩ := Nat.max_le.mp e
        exact Path.low_lam (Nat.le_of_succ_le_succ v) w (f _)
      · exact Path.high_lam e (f _)
  | @app Γ a b f t ih iu =>
    have r : Head (.app f t) → Limited M b ∧ Enough A M B (.app f t) := by
      intro h
      cases h with
      | app h l =>
        obtain ⟨m,q⟩ := (ih B p g.1).2 h
        exact ⟨m.2.2,q t ((iu B p g.2).1 l m.2.1)⟩
    refine ⟨?_,r⟩
    intro l _
    cases l with
    | base h => exact (r h).2

/-- On every ground body there are enough individual edits to pay
for its maximum nesting of function binders. The same family of
edits works across all inputs satisfying the slot conditions. -/
theorem edits (s : Symbols M A) (t : Tm Γ (O i)) (B : Labels Γ)
    (p : InRange M Γ) (g : Uses A t) (l : Long t) :
    ∃ n, ∃ X : Batch Γ (O i), Edits A B true n t X ∧ Ground.expense t ≤ n*M ∧
      ∀ d (e : Env Γ), Input B d e → Paid (readings e X) := by
  obtain ⟨n,X,h,c,u⟩ := (paths s t B p g).1 l trivial
  exact ⟨_,_,h,u,fun d e v => (c d e v).2⟩

end Matching.Callback
