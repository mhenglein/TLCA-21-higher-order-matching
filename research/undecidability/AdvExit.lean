import AdvReflect

/-! The child interface. At the pair of ghost inputs one permitted
exit skips the continuation. The other exit has one data expression
covering every possible input pair. -/
namespace Matching.Adversary.Arena

open Trim
open Powers (Model dark Counts nil)
variable {D : Type} {n m : Nat} {Γ Δ : Ctx} {T a b : Ty}
  {L : Language D} {e : Engine D T}

def ChildCases (L : Language D) (e : Engine D T) (h : Family D n [] (Child T)) :=
  (∃ y : Family D n [] Ans, Good (L := L) Ans y ∧ ∀ w z k (c : Model Obs),
    h w z k (e.token w.mode (w.slots none)) (e.token w.mode (w.slots none)) c = y w z k) ∨
  (∃ u : Row D (n+2) → Model A, Term L A u ∧ ∀ w z k (i : D × D) (c : Model Obs),
    h w z k (e.token w.mode i.1) (e.token w.mode i.2) c = c (u (more w i)))

theorem empty_env (z : Assignment Counts []) : @Eq (Assignment Counts []) z nil := by
  funext _ i
  cases i

theorem as_term (p : Pure a) {v : Family D n [] a} (h : Good (L := L) a v) :
    ∃ s : Row D n → Model a, Term L a s ∧ ∀ w z k, v w z k = s w := by
  obtain ⟨s,u,l⟩ := (pure_iff p).mp h
  have r : (fun w (_ : Assignment Counts []) => s w nil) = s := by
    funext w z
    exact congrArg (fun t : Assignment Counts [] => s w t) (empty_env z).symm
  refine ⟨fun w => s w nil,?_,?_⟩
  · unfold Term
    rw [r]
    exact u
  · intro w z k
    rw [l,empty_env z]

theorem good_primitive (p : Pure a) {s : Row D n → Model a} (h : L.atom a s) :
    Good (L := L) (Γ := Γ) a (fun w _ _ => s w) :=
  (pure_iff p).mpr ⟨_,.atom h,fun _ _ _ => rfl⟩

theorem pure_answer : Pure A := by
  have c : Pure C := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  exact ⟨c,c⟩

theorem good_token (p : Valid L e) (j : Name n) :
    Good (L := L) (Γ := Γ) T (fun w _ _ => e.token w.mode (w.slots j)) :=
  good_primitive p.pure (p.token _)

theorem good_observer (i : Nat) :
    Good (L := L) (n := n) (Γ := Γ) Obs (fun _ _ k => k i) := by
  intro m Δ ρ σ τ v h
  cases Δ with
  | cons => exact True.intro
  | nil =>
    obtain ⟨s,u,l⟩ := as_term pure_answer h
    exact Or.inr ⟨τ i,s,u,fun w z k => congrArg (k (τ i)) (l w z k)⟩

end Matching.Adversary.Arena
