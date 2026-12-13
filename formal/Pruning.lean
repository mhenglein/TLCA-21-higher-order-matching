import StretchWidth

/-! The local bound survives both semantic cuts. A function prefix
    cannot be discarded on its own, since that could change the role
    assigned to the next argument. -/
namespace Matching.StretchWidth
open Visibility Live

variable {Γ : Ctx} {a b : Ty} {k : Nat} {m : Mark} {r : Roles Γ} {q : Bool}

inductive Drops : {Γ : Ctx} → {a : Ty} → Bool → Tm Γ a → Tm Γ a → Prop
  | same : Drops p t t
  | discard {Γ : Ctx} {a : Ty} (t : Tm Γ a) : Drops true t (spare Γ a)
  | lam : Drops true t u → Drops true (.lam t) (.lam u)
  | app : Drops false f g → Drops true t u → Drops p (.app f t) (.app g u)

theorem stays {t u : Tm Γ a} (e : Drops false t u) (r : Roles Γ) :
    fixed r u = fixed r t := by
  induction t with
  | var | con | lam => cases e; rfl
  | app f t l _ =>
    cases e with
    | same => rfl
    | app g _ => exact l g r

theorem free_spare (a : Ty) (Γ : Ctx) : refs (spare Γ a) = [] := by
  induction a generalizing Γ with
  | atom => rfl
  | arr a b _ ih => simp [spare,refs,ih]

theorem kept {p : Bool} {t u : Tm Γ a} (e : Drops p t u) : refs u ⊆ refs t := by
  induction e with
  | same => exact fun _ k => k
  | discard => rw [free_spare]; exact List.nil_subset _
  | lam _ ih => exact List.filter_subset _ ih
  | app _ _ l h =>
    rw [refs,refs]
    intro i z
    exact List.mem_append.mpr ((List.mem_append.mp z).imp (fun y => l y) (fun y => h y))

theorem unused (a : Ty) (m : Mark) (r : Roles Γ) (q : Bool) : Local k r q m (spare Γ a) := by
  induction a generalizing Γ with
  | atom => trivial
  | arr a b _ ih =>
    refine ⟨?_,ih _⟩
    have h : active (spare Γ (a ⇒ b)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i e
      have z := mem.mp e
      rw [free_spare] at z
      cases z
    change recent m (spare Γ (a ⇒ b)) ≤ k
    rw [recent,h]
    exact Nat.zero_le _

theorem preserve {p : Bool} {t u : Tm Γ a} (e : Drops p t u)
    (h : Local k r q m t) : Local k r q m u := by
  induction e generalizing q m with
  | same => exact h
  | discard => exact unused _ _ _ _
  | lam e ih =>
    exact ⟨Nat.le_trans (filtered _ (kept (.lam e))) h.1,ih h.2⟩
  | app g y l z =>
    have e := stays g r
    refine ⟨Nat.le_trans (filtered _ (kept (.app (p := true) g y))) h.1,l h.2.1,?_⟩
    unfold enter
    rw [e]
    exact z h.2.2

theorem atoms (t : Tm Γ a) (n : Nat) :
    (Long t → Drops true t (AtomPath.cut t n)) ∧
    (Head t → 0 < n → Drops false t (AtomPath.cut t n)) := by
  induction t generalizing n with
  | var | con =>
    cases n with
    | zero => exact ⟨fun _ => .discard _,fun _ e => False.elim (Nat.lt_irrefl _ e)⟩
    | succ => exact ⟨fun _ => .same,fun _ _ => .same⟩
  | lam t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro h
    cases n with
    | zero => exact .discard _
    | succ n => cases h with | lam ht => exact .lam ((ih _).1 ht)
  | app f t ihf iht =>
    cases n with
    | zero => exact ⟨fun _ => .discard _,fun _ e => False.elim (Nat.lt_irrefl _ e)⟩
    | succ n =>
      have z (p : Bool) (h : Head (.app f t)) :
          Drops p (.app f t) (AtomPath.cut (.app f t) (n+1)) := by
        cases h with
        | app hf ht => exact .app ((ihf _).2 hf (Nat.zero_lt_succ _)) ((iht _).1 ht)
      refine ⟨?_,fun h _ => z false h⟩
      intro h
      cases h with | base e => exact z true e

theorem guarded {i : Nat} {t u : Tm Γ (.atom i)} (e : Drops false t u)
    (p : Mode) (d n : Nat) : Drops true t (Tally.replace p d n u).1 := by
  unfold Tally.replace
  split
  · exact .discard _
  · cases e with
    | same => exact .same
    | app g y => exact .app g y

theorem labels (w : Tally.Price) (p : Mode) (t : Tm Γ a) (r : Roles Γ) (q : Bool) (d : Nat) :
    (Long t → Drops true t (Tally.cut w p r q d t).1) ∧
    (Head t → Drops false t (Tally.cut w p r false d t).2) := by
  induction t generalizing q d with
  | var | con =>
    refine ⟨?_,fun _ => .same⟩
    intro h; cases h
    exact guarded .same _ _ _
  | lam t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro h; cases h with | lam ht => exact .lam ((ih _ _ _).1 ht)
  | app f t ihf iht =>
    have z : Head (.app f t) → Drops false (.app f t) (Tally.cut w p r false d (.app f t)).2 := by
      intro h
      cases h with
      | app hf ht => exact .app ((ihf r false d).2 hf) ((iht _ _ _).1 ht)
    refine ⟨?_,z⟩
    intro h; cases h with | base e => exact guarded (z e) _ _ _

theorem varies (w : Tally.Price) (p : Mode) (σ : Sub Γ []) (l : Tally.Normal σ)
    {a : Ty} (x : Var Γ a) : Drops true (σ x) (Tally.vary w p σ x) := by
  induction x with
  | vz => exact (labels _ _ _ _ _ _).1 (l .vz)
  | vs x ih => exact ih (fun i => σ (.vs i)) (fun i => l (.vs i))

end Matching.StretchWidth
