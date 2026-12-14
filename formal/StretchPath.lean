import StretchRegular

namespace Matching.StretchOps

open Callback
open CompleteHead (Clean)

variable {Γ : Ctx} {a b : Ty} {M i m n : Nat} {B : Labels Γ} {A : Sig}

theorem span_all (f : Tm Γ (Iter a b m)) (v : Vec m (Tm Γ a))
    (p : span B f ≤ n) (h : ∀ j, span B (v j) ≤ n) :
    span B (feed f v) ≤ n := by
  induction m with
  | zero => exact p
  | succ m ih =>
    exact ih (.app f (v 0)) (fun j => v j.succ)
      (Nat.le_trans (span_step B _ _) (Nat.max_le.mpr ⟨p,h 0⟩)) (fun _ => h _)

theorem bank_path {y : Var Γ (H i (m+1))} {g : Panel Γ i (m+1)}
    (p : B y = .bank g) (l : Limited M (H i (m+1)))
    (v : Args Γ i (m+1)) (q : ∀ j, Way A M B (v j)) :
    Way A M B (feed (.var y) v) := by
  obtain ⟨j,z⟩ := largest_child (fun k => span B (v k))
  obtain ⟨n,X,w,s,u⟩ := q j
  have c := fun k => (q k).clean
  refine ⟨_,_,Edits.bank p c w,Clear.bank p c w s,?_⟩
  apply span_all _ _ (Nat.zero_le _)
  intro k
  refine Nat.le_trans (z k) (Nat.le_trans u ?_)
  rw [Nat.succ_mul]
  exact Nat.add_le_add_left l.1 _

theorem Good.var (x : Var Γ a) (c : Limited M a) : Good A M B (.var x) := by
  cases p : B x with
  | low h =>
    exact (Regular.start (t := .var x) ⟨.inl rfl,trivial⟩ rfl).finish h
  | rigid a =>
    exact Good.skip ⟨.inl rfl,trivial⟩ (by rw [stops,p];rfl) rfl
  | bank g => exact Good.host (bank_path p c)

theorem Good.con (j : Nat) (u : Allowed A a j) : Good A M B (.con j : Tm Γ a) :=
  Good.skip ⟨.inl rfl,u⟩ rfl rfl

theorem ways (s : Symbols M A) (t : Tm Γ a) (B : Labels Γ)
    (p : InRange M Γ) (g : Uses A t) :
    (Long t → Limited M a → Way A M B t) ∧
    (Head t → Limited M a ∧ Good A M B t) := by
  induction t with
  | var x =>
    have m := p _ x.mem
    refine ⟨?_,fun _ => ⟨m,Good.var x m⟩⟩
    intro l _
    cases l; exact Good.var x m
  | @con Γ a j =>
    have m := s _ j g
    refine ⟨?_,fun _ => ⟨m,Good.con _ g⟩⟩
    intro l _
    cases l; exact Good.con _ g
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro l u
    cases l with
    | lam l =>
      exact Way.lam ((ih _ (range_cons p u.2.1) g).1 l u.2.2)
  | @app Γ a b f t ih iu =>
    have r : Head (.app f t) → Limited M b ∧ Good A M B (.app f t) := by
      intro h
      cases h with
      | app h l =>
        obtain ⟨m,q⟩ := (ih B p g.1).2 h
        exact ⟨m.2.2,q t ((iu B p g.2).1 l m.2.1)⟩
    refine ⟨?_,r⟩
    intro l _
    cases l with
    | base h => exact (r h).2

/-- Single edits covering the nesting up to cut heads, simultaneous
over all inputs with the designated gates. -/
theorem offers (s : Symbols M A) (t : Tm Γ (O i)) (B : Labels Γ)
    (p : InRange M Γ) (g : Uses A t) (l : Long t) :
    ∃ n, ∃ X : Batch Γ (O i), Edits A B true n t X ∧ span B t ≤ n*M ∧
      ∀ d (e : Env Γ), Inputs B d e → Paid (readings e X) := by
  obtain ⟨n,X,h,c,u⟩ := (ways s t B p g).1 l trivial
  exact ⟨_,_,h,u,fun d e v => (c d e v (Nat.le_add_right 1 2)).2.2⟩

end Matching.StretchOps
