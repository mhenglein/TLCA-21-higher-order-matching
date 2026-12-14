import AdvExit

/-! Supply two new registers and a new observer, then read the single
uniform exit. Returning through the fresh observer gives a data term
for every pair. Any older exit can be specialized at the ghost pair. -/
namespace Matching.Adversary.Arena

open Trim
open Powers (Model dark Counts nil)
variable {D : Type} {n m : Nat} {Γ Δ : Ctx} {T a b : Ty}
  {L : Language D} {e : Engine D T}


def ghostIndex (n : Nat) : Index (n+2) n :=
  Queue.extendBy none (Queue.extendBy none some)

def pushObs (c : Model Obs) (k : Kappa) : Kappa
  | 0 => c
  | i+1 => k i

theorem forget_pair (w : Row D n) (i : D × D) :
    pull (olderIndex n) (more w i) = w := by
  have f : (more w i).slots ∘ point (olderIndex n) = w.slots := by
    funext j
    cases j <;> rfl
  rw [pull,f]
  rfl

theorem ghost_pair (w : Row D n) :
    pull (ghostIndex n) w = more w (w.slots none,w.slots none) := by
  unfold pull more
  congr 1
  funext j
  rcases j with _|j
  · rfl
  cases j using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem ghost_term {u : Row D (n+2) → Model A} (q : Term L A u) :
    Term L A (fun w => u (more w (w.slots none,w.slots none))) := by
  have p := data_rebase q (ghostIndex n) (fun i => i)
  simp only [ghost_pair] at p
  exact p

def probeChild (e : Engine D T) (h : Family D n [] (Child T)) : Family D (n+2) [] Ans :=
  fun w z k => h (pull (olderIndex n) w) z (fun i => k (i+1))
    (e.token w.mode (w.slots (some 0))) (e.token w.mode (w.slots (some 1))) (k 0)

theorem probe_good (p : Valid L e) {h : Family D n [] (Child T)}
    (q : Good (L := L) (Child T) h) :
    Good (L := L) Ans (probeChild e h) := by
  exact good_app (good_app (good_app
    (good_rebase (a := Child T) (f := h) (L := L) q (olderIndex n)
      (Δ := []) (fun i => i) Nat.succ)
    (good_token p (some 0))) (good_token p (some 1))) (good_observer 0)

theorem probe_eval (h : Family D n [] (Child T)) (w : Row D n) (z) (k) (i : D × D)
    (c : Model Obs) :
    probeChild e h (more w i) z (pushObs c k) =
      h w z k (e.token w.mode i.1) (e.token w.mode i.2) c := by
  rw [probeChild,forget_pair]
  rfl

theorem child_cases (p : Valid L e) {h : Family D n [] (Child T)}
    (q : Good (L := L) (Child T) h) : ChildCases L e h := by
  rcases probe_good p q with b|⟨j,u,c,b⟩
  · refine Or.inl ⟨fun _ _ _ => none,Or.inl (fun _ _ _ => rfl),?_⟩
    intro w z k f
    exact (probe_eval (e := e) h w z k (w.slots none,w.slots none) f).symm.trans (b _ _ _)
  · cases j with
    | zero =>
      refine Or.inr ⟨u,c,?_⟩
      intro w z k i f
      exact (probe_eval (e := e) h w z k i f).symm.trans (b _ _ _)
    | succ j =>
      refine Or.inl ⟨fun w _ k => k j (u (more w (w.slots none,w.slots none))),
        Or.inr ⟨j,_,ghost_term (u := u) c,fun _ _ _ => rfl⟩,?_⟩
      intro w z k f
      exact (probe_eval (e := e) h w z k (w.slots none,w.slots none) f).symm.trans (b _ _ _)

end Matching.Adversary.Arena
