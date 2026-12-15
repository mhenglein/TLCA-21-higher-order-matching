import CompleteHeadEdit

namespace Matching.CompleteHead

variable {Γ : Ctx} {a : Ty} {r : Labels Γ} {e d : Rates Γ}

def saved (j n l : Nat) := if n ≤ j ∧ j < n + l then 1 else 0

theorem split_saved (j n l m : Nat) :
    saved j n (l+m) = saved j n l + saved j (n+l) m := by
  unfold saved
  split <;> split <;> split <;> omega

theorem cheaper_fill (h : Supports r e d) (x : Var Γ a) (j n : Nat) :
    Cmp (saved j n (marked (r x))) a (charge e (fill (r x) (some j) n x)) (d x) := by
  cases eq : r x with
  | none =>
    have s : saved j n (marked (none : Slot a)) = 0 := by
      change saved j n 0 = 0
      unfold saved
      split <;> omega
    rw [s]
    exact h.1 x
  | some t =>
    by_cases z : j = n
    · subst j
      simp only [marked,Option.isSome_some,Bool.toNat_true,saved,Nat.le_refl,
        Nat.lt_succ_self,and_self,ite_true,fill,charge_ren]
      have w : (fun b (i : Var [] b) => e (vac i)) = @emptyRates := by
        funext _ i; cases i
      rw [w]
      exact h.2 x t eq
    · have s : saved j n (marked (some t)) = 0 := by
        change saved j n 1 = 0
        unfold saved
        split <;> omega
      rw [s]
      simp only [fill,Option.some.injEq,z,ite_false]
      exact h.1 x

theorem cheaper_edit (h : Supports r e d) (t : Tm Γ a) (j n : Nat) :
    Cmp (saved j n (count r t)) a (charge e (edit (some j) r n t)) (charge d t) := by
  induction t generalizing n with
  | var x => exact cheaper_fill h x j n
  | con =>
    have s : saved j n 0 = 0 := by unfold saved; split <;> omega
    rw [count,s]
    exact cmp_zero _
  | app f t ih iu =>
    rw [count,split_saved]
    exact cmp_ap (ih h n) (iu h (n + count r f))
  | lam _ ih =>
    rw [Cmp]
    intro u v g
    exact ih (supports_local h g) n

theorem cheaper (h : Supports r e d) (t : Tm Γ a) (p : Plan a) (j n : Nat) :
    pay a p (charge e (change (some j) n r p t)) + saved j n (uses r p t) ≤ pay a p (charge d t) := by
  induction t with
  | var | con | app => exact pay_mono p (cheaper_edit h _ j n)
  | lam _ ih => exact ih (supports_add h p.1) p.2

theorem replace {K : Sig} {p : Plan a} {t : Tm [] a} (w : Valid K a p)
    (l : Long t) (u : Uses K t) (j n : Nat) :
    ∃ v, Long v ∧ Uses K v ∧ Conv (change (some j) n noLabels p t) v ∧
      pay a p (charge emptyRates v) + saved j n (uses noLabels p t) ≤ pay a p (charge emptyRates t) := by
  have g := clean_change (r := noLabels) (by intro _ i; cases i) w ⟨(ready _).1 l,u⟩ (some j) n
  obtain ⟨v,f,o,c,s⟩ := normalize (pay_mono p) empty_stable g
  have h : Supports noLabels emptyRates emptyRates := ⟨empty_stable,by intro _ i; cases i⟩
  exact ⟨v,f,o,c,Nat.le_trans (Nat.add_le_add_right s _) (cheaper h _ p j n)⟩

end Matching.CompleteHead
