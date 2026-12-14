import AdvSwitchLeaf

/-! Without the third test one may compute any Boolean function
that agrees on the two constant assignments. -/
namespace Matching.Adversary.Switch

open Trim Hidden

variable {n : Nat} {Γ : Ctx}

theorem left_eval (b : Bool) : Conv (Γ := Γ) (.app E (scale b)) (scale b) := by
  cases b <;> exact conv_iff.mpr rfl

theorem right_eval (b : Bool) : Conv (Γ := Γ) (.app N (scale b)) one := by
  cases b <;> exact conv_iff.mpr rfl

theorem selects (a b c : Bool) :
    Conv (Γ := Γ) (.app (.app (flag a) (scale b)) (scale c))
      (scale (if a then b else c)) := by
  cases a with
  | false =>
    apply (compute N E _ _).trans
    exact (Conv.app (Conv.app (Conv.refl _) (right_eval b)) (left_eval c)).trans
      (by apply by_eval; intro e; rfl)
  | true =>
    apply (compute E N _ _).trans
    exact (Conv.app (Conv.app (Conv.refl _) (left_eval b)) (right_eval c)).trans
      (by apply by_eval; intro e; rfl)

theorem strip (u : Fin (n+1) → Bool) (t : Tm (inputs n []) C) :
    sub (assign u) (ren shift t) = sub (assign (fun i : Fin n => u i.succ)) t :=
  sub_ren t shift (assign u)

theorem table (P : (Fin n → Bool) → Bool) (u : Fin n → Bool) :
    Conv (sub (assign u) (compile P)) (scale (!(P u))) := by
  induction n with
  | zero =>
    have e : u = Fin.elim0 := by funext i; exact Fin.elim0 i
    subst u
    rw [compile]
    cases (P Fin.elim0) <;> exact .refl _
  | succ n ih =>
    let v : Fin n → Bool := fun i => u i.succ
    have hp := ih (fun z => P (prepend true z)) v
    have hn := ih (fun z => P (prepend false z)) v
    rw [compile,sub,sub,strip,strip]
    refine (Conv.app (Conv.app (.refl _) hp) hn).trans ?_
    refine (selects (u 0) (!(P (prepend true v))) (!(P (prepend false v)))).trans ?_
    have e : prepend (u 0) v = u := by
      funext i
      cases i using Fin.cases <;> rfl
    cases r : u 0 <;> rw [r] at e <;> simp only [Bool.false_eq_true,if_false,if_true,e] <;>
      exact .refl _

theorem two_only (P : (Fin n → Bool) → Bool)
    (l : P (fun _ => false) = false) (h : P (fun _ => true) = true) :
    ∃ v : Tm (inputs n []) C, Conv (response v (flag false)) one ∧
      Conv (response v (flag true)) two ∧ ∀ u, Conv (sub (assign u) v) (scale (P u)) := by
  let v := compile (fun u => !(P u))
  have p (u) : Conv (sub (assign u) v) (scale (P u)) := by
    simpa only [v,Bool.not_not] using table (fun u => !(P u)) u
  refine ⟨v,?_,?_,p⟩
  · have e := p (fun _ => false)
    rw [l] at e
    exact e
  · have e := p (fun _ => true)
    rw [h] at e
    exact e

end Matching.Adversary.Switch
