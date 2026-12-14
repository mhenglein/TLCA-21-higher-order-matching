import CompleteHeadWeight

namespace Matching.CompleteHead
open Visibility

variable {P : Problem} {Γ : Ctx} {a : Ty} {R : Fees} {r : Roles Γ}
  {u : Labels Γ} {k : Nat}

theorem bound (k : Nat) (t : Tm Γ a) (r : Roles Γ) (u : Labels Γ)
    (ctx : Context P R r u) (g : Uses P.alphabet t) (d : Nat) :
    (Long t → a ∈ P.palette → ∀ q : Bool, (q = false → allowed R true a) →
      d ≤ k → Spent P R k d (count u t) r q t) ∧
    (Head t → Ty.atom a.result ∈ P.palette →
      next d (fixed r t) ≤ k → Stem P R k d r u t) := by
  induction t generalizing d with
  | var x =>
    have step : next d (fixed r (.var x)) ≤ k → Stem P R k d r u (.var x) :=
      fun _ => ⟨ctx.1 x.mem,ctx.2 x,.var _,trivial,Nat.zero_le _⟩
    refine ⟨?_,fun _ _ => step⟩
    intro l _ q _ le
    cases l with
    | base h => exact stop h le q step
  | @con Γ a i =>
    have step : Ty.atom a.result ∈ P.palette → next d true ≤ k →
        Stem P R k d r u (.con i : Tm Γ a) := fun m _ =>
      ⟨palette_symbol g m,(by simp [fixed]),.con _,g,Nat.zero_le _⟩
    refine ⟨?_,fun _ => step⟩
    intro l m q _ le
    cases l with
    | base h => exact stop h le q (step (result_mem m))
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro l m q ok le
    cases l with
    | lam h =>
      obtain ⟨ma,mb⟩ := palette_closed m
      have c := enter (q := q) (s := none) ctx ma (fun e => free (ok e).1)
      exact spend_lam ((ih _ _ c g d).1 h mb q (fun e => (ok e).2) le)
  | @app Γ a b f t ihf iht =>
    have step : Head (.app f t) → Ty.atom b.result ∈ P.palette →
        next d (fixed r f) ≤ k → Stem P R k d r u (.app f t) := by
      intro h m le
      cases h with
      | app hf ht =>
        have v := (ihf r u ctx g.1 d).2 hf m le
        have ma := (palette_closed v.1).1
        exact combine v le ((iht r u ctx g.2 _).1 ht ma _ (fun e => paid_arg (v.2.1 e)) le)
    refine ⟨?_,step⟩
    intro l m q _ le
    cases l with
    | base h => exact stop h le q (step h (result_mem m))

theorem root (t : Tm Γ a) (ctx : Context P R r u) (g : Uses P.alphabet t)
    (l : Long t) (m : a ∈ P.palette) {p : Plan a} (w : Budgeted R a p) :
    Spent P R k 0 (uses u p t) r false t := by
  induction t with
  | var | con | app =>
    cases l with
    | base h => exact (bound _ _ _ _ ctx g 0).1 (.base h) m false (fun _ => trivial) (Nat.zero_le _)
  | lam _ ih =>
    cases l with
    | lam h =>
      obtain ⟨ma,mb⟩ := palette_closed m
      have c := enter (q := false) (s := p.1) ctx ma (fun _ => w.1)
      exact spend_lam (ih c g h mb w.2)

def budget (P : Problem) (R : Fees) :=
  (heads (nf P.rhs) + heads (nf P.rhs) + 1) * largest P R

theorem width {ps : Plans P.unknowns} {rank : Nat → Nat}
    (ok : GoodPlans P.alphabet ps) (g : Guarded P ps)
    (h : ∀ {a} (x : Var P.unknowns a), Budgeted (countFunctions rank) a (ps x))
    (s : Solvable P) : Ground.Affordable P (budget P (countFunctions rank)) := by
  obtain ⟨σ,e,f,n⟩ := occurrences ok g s
  obtain ⟨k,le,z⟩ := layer_solution e (fun i => (f i).1)
  refine ⟨_,z,?_⟩
  intro a x
  obtain ⟨l,u⟩ := f x
  have m : a ∈ P.palette := List.mem_flatMap.mpr
    ⟨a,List.mem_append_left _ x.mem,a.mem_pieces⟩
  have ctx : Context P (countFunctions rank) closedRoles noLabels :=
    ⟨by simp,by intro _ i; cases i⟩
  obtain ⟨lo,gu,d⟩ := root (k := k) (σ x) ctx u l m (h x)
  rw [count_expense] at d
  refine ⟨lo,gu,Nat.le_trans d ?_⟩
  unfold fuel budget
  rw [Nat.sub_zero,Nat.succ_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add le (Nat.le_trans (uses_le ps σ x) n)))
    (weight_le _ m)

end Matching.CompleteHead
