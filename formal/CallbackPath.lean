import CallbackSequence

namespace Matching.Callback

open Ground (expense)
open CompleteHead (Clean)

variable {Γ : Ctx} {a b : Ty} {M i m n : Nat} {B : Labels Γ} {A : Sig}

theorem largest_child (v : Fin (m+1) → Nat) : ∃ j, ∀ k, v k ≤ v j := by
  induction m with
  | zero =>
    refine ⟨0,?_⟩
    intro k
    rw [show k = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt))]
    exact Nat.le_refl _
  | succ m ih =>
    obtain ⟨j,u⟩ := ih (fun k => v k.succ)
    rcases Nat.le_total (v 0) (v j.succ) with p | p
    · refine ⟨j.succ,?_⟩
      intro k
      cases k using Fin.cases with
      | zero => exact p
      | succ k => exact u k
    · refine ⟨0,?_⟩
      intro k
      cases k using Fin.cases with
      | zero => exact Nat.le_refl _
      | succ k => exact Nat.le_trans (u k) p

theorem expense_all (f : Tm Γ (Iter a b m)) (v : Vec m (Tm Γ a))
    (p : expense f ≤ n) (h : ∀ j, expense (v j) ≤ n) :
    expense (feed f v) ≤ n := by
  induction m with
  | zero => exact p
  | succ m ih =>
    exact ih (.app f (v 0)) (fun j => v j.succ)
      (Nat.max_le.mpr ⟨p,h 0⟩) (fun _ => h _)

theorem bank_path {y : Var Γ (H i (m+1))} {g : Panel Γ i (m+1)}
    (p : B y = .bank g) (l : Limited M (H i (m+1)))
    (v : Args Γ i (m+1)) (q : ∀ j, Path A M B (v j)) :
    Path A M B (feed (.var y) v) := by
  obtain ⟨j,z⟩ := largest_child (fun k => expense (v k))
  obtain ⟨n,X,w,s,u⟩ := q j
  have c := fun k => (q k).clean
  refine ⟨_,_,Edits.bank p c w,Sound.bank p c w s,?_⟩
  apply expense_all _ _ (Nat.zero_le _)
  intro k
  refine Nat.le_trans (z k) (Nat.le_trans u ?_)
  rw [Nat.succ_mul]
  exact Nat.add_le_add_left l.1 _

theorem Enough.var (x : Var Γ a) (c : Limited M a) : Enough A M B (.var x) := by
  cases p : B x with
  | low h =>
    exact (Ordinary.start (t := .var x) ⟨.inl rfl,trivial⟩ rfl).finish h
  | rigid a =>
    apply Rigid.finish _ c
    refine Rigid.start ⟨.inl rfl,trivial⟩ rfl ?_
    intro d e h
    have v : Spec e (B x) (e x) := h.spec x
    rw [p] at v
    exact v
  | bank g => exact Enough.host (bank_path p c)

theorem Enough.con (j : Nat) (u : Allowed A a j) (c : Limited M a) :
    Enough A M B (.con j : Tm Γ a) :=
  (Rigid.start (t := (.con j : Tm Γ a)) ⟨.inl rfl,u⟩ rfl
    (fun _ _ _ => ⟨plain (fun _ => .con j),rfl⟩)).finish c

end Matching.Callback
