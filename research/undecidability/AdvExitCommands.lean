import AdvExitApplication

/-! Control application commutes with all three extensions. A renaming
of registers preserves the distinguished slot used for the first call. -/
namespace Matching.Adversary.Arena

open Trim
open Powers (Model dark Counts nil)
variable {D : Type} {n m : Nat} {Γ Δ : Ctx} {T a b : Ty}
  {L : Language D} {e : Engine D T}

theorem good_stop (p : Valid L e) :
    Good (L := L) (n := n) (Γ := Γ) (Halt T)
      (fun w _ _ s k => k (e.done w.mode (w.slots none) s)) := by
  intro m Δ ρ σ τ s h j Θ f g l k q
  cases Θ with
  | cons => exact True.intro
  | nil => exact done_application p (good_rebase h f g l) q

theorem good_step (p : Valid L e) (c : ChildLaw L e) (a : Act) :
    Good (L := L) (n := n) (Γ := Γ) (Step T)
      (fun w _ _ => e.action w.mode (w.slots none) a) := by
  intro m Δ ρ σ τ s hs
  intro j Θ r u v t ht
  intro l Ξ f g x h hh
  intro i Φ b d y k hk
  cases Φ with
  | cons => exact True.intro
  | nil =>
    exact action_application p a
      (good_rebase (good_rebase (good_rebase hs r u v) f g x) b d y)
      (good_rebase (good_rebase ht f g x) b d y)
      (c (h := rebase h b d y) (good_rebase (a := Child T) (f := h) (L := L) hh b d y)) hk

theorem good_witness (x : Tm [] (Goal T)) :
    Good (L := L) (n := n) (Γ := Γ) (Goal T) (fun _ _ _ => eval dark nil x) :=
  fundamental (L := L) (n := n) (Γ := Γ) x
    (fun i _ _ _ => nil i) (fun i => nomatch i)

theorem good_execution (p : Valid L e) (c : ChildLaw L e) (x : Tm [] (Goal T)) :
    Good (L := L) (Γ := []) Ans
      (fun w _ k => execute e (eval dark nil x) w (k 0)) := by
  have a : Good (L := L) (n := 1) (Γ := []) (Goal T) (fun _ _ _ => eval dark nil x) :=
    good_witness x
  exact good_app (good_app (good_app (good_app (good_app (good_app a
    (good_token p (some 0))) (good_stop p)) (good_step p c (.put true)))
    (good_step p c (.put false))) (good_step p c .get)) (good_observer 0)

theorem extracts (p : Valid L e) (c : ChildLaw L e) (x : Tm [] (Goal T)) :
    Extracts L e x := by
  rcases good_execution p c x with k|⟨i,v,h,k⟩
  · exact Or.inl (fun w f => k w nil (fun _ => f))
  · exact Or.inr ⟨v,h,fun w f => k w nil (fun _ => f)⟩

end Matching.Adversary.Arena
