import StretchPanel

namespace Matching.StretchOps

open Callback
open CompleteHead (toll Cmp charge cmp_pay cmp_toll cmp_charge altered Clean)
open TraceCut (Trial)

/-- A common term using only earlier variables can always be priced
below the new head. Its semantic obligation remains explicit. -/
def Switch (σ : Sub Γ Δ) (t : Tm Δ a) (u : Tm Γ a) :=
  ∀ (p : Trial Δ) (n : Nat), Visibility.Safe a
    (altered (fun _ => eval rigid reflectVars (sub p.give t)) n
      (eval rigid (expand σ p).actual u))

variable {Γ Δ : Ctx} {a : Ty} {F : Frame} {A : Sig} {M i r m : Nat}
  {σ : Sub Γ Δ} {u : Tm Γ a} {t : Tm Δ a}

theorem Setup.mark (h : Setup F M A σ) (v : Plug t) (l : Scale F M a)
    (low : a.order ≤ 4) (c : Clean A false u) (s : Switch σ t u) :
    Setup F M A (push t σ) := by
  obtain ⟨g,w,q⟩ := h
  let x := charge w.rates u
  have weak : Cmp 0 a x x := cmp_charge w.price.1 _
  have k : Cmp 0 a (toll 1 a x) (toll 1 a x) :=
    cmp_toll (l := 0) weak (Nat.le_refl _)
  refine ⟨g.add v,⟨stackL w.labels (.rigid a),extendPlan w.plan (some u),
    extend (toll 1 a x) w.rates,w.types.enter l,w.fees.enter k trivial,
    Prepared.enter w.prepared ?_,Priced.enter w.price k ?_⟩,?_⟩
  · intro y e; cases e; exact c
  · intro y e; cases e; exact cmp_pay weak (Nat.le_refl _)
  · intro p
    rw [extend_trial,grow_constant]
    refine ⟨(q p).1.push (trusted_names _ _ _) (twins _ false) trivial,?_⟩
    apply Permit.enter (q p).2
    intro n
    exact ⟨low,s _ _⟩

theorem derived (p : Trial Δ) (x : Var Γ a) :
    (expand σ p).actual x = eval rigid p.actual (σ x) := by
  change eval rigid reflectVars (sub p.give (σ x)) = _
  rw [eval_sub]
  rfl

theorem safe_plan {y : Var Δ (Signal i r m)} {p : Var Γ (G i r)} {h : Var Γ (H i m)}
    (v : σ p = projection y) (w : σ h = unary y) :
    Switch σ (.var y) (back p h) := by
  intro q n
  have a := derived (σ := σ) q p
  have b := derived (σ := σ) q h
  rw [v,eval_projection] at a
  rw [w,eval_unary] at b
  rw [recipe _ _ _ (q.actual y) a b]
  exact rebuild_safe (q.give y) n

end Matching.StretchOps
