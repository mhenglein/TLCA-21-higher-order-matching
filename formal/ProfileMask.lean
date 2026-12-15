import ProfileSupport
import ProfileSingle

/-! Every generated argument has an erased companion. Switching to
that companion at a given position is supported even when arguments to
the very same function vary with the mask. -/
namespace Matching.Profile

open CallCode
open Visibility (heads)

variable {D : Closed} {F : Frame} {a : Ty}

theorem stable {v : F.Value a} (p : Real F a v) (D : Closed) : Safe D F a (fun _ => v) := by
  induction p with
  | symbol => exact safe_tag _ _ _ _
  | term s t e h ih =>
    exact safe_eval t (fun _ => s) (fun _ => e) (fun _ _ => safe_tag _ _ _ _) (fun _ => h) ih

def swap {X : Type} (j : Nat) (x y : X) (m : Mask) := if m j then x else y

theorem visible (c : Code) : 1 ≤ heads c := by
  induction c with
  | var | con => exact Nat.le_refl _
  | lam _ ih => exact ih
  | app _ _ _ ih _ => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem origin (D : Closed) (F : Frame) (a : Ty) (p : Option Code) (j : Nat) :
    Safe D F a (swap j (tag F a p) (tag F a none)) := by
  have e : swap j (tag F a p) (tag F a none) =
      fun m => (F.view a).up (fun _ => swap j p none m) := by
    funext m
    simp only [swap]
    split <;> rfl
  rw [e]
  apply (support_view D F a).2
  intro _ c _ h
  refine ⟨[j],visible c,?_⟩
  intro m w
  simp only [swap,w _ List.mem_cons_self,full,ite_true] at h ⊢
  exact h

theorem companion {v : F.Value a} (p : Real F a v) (D : Closed) (j : Nat) :
    ∃ z, Real F a z ∧ Pure F a z ∧ Safe D F a (swap j v z) := by
  induction p with
  | symbol a u => exact ⟨_,.symbol a none,blank F a,origin _ _ _ _ _⟩
  | @term Γ a s t e h ih =>
    let u : Assignment F.Base Γ := fun i => Classical.choose (ih i)
    have g {b} (i : Var Γ b) :
        Real F b (u i) ∧ Pure F b (u i) ∧ Safe D F b (swap j (e i) (u i)) :=
      Classical.choose_spec (ih i)
    have hu : In F u := fun i => (g i).1
    refine ⟨_,.term erased t u hu,closed t u hu (fun i => (g i).2.1),?_⟩
    have d : swap j (eval (headsOf F s) e t) (eval (headsOf F erased) u t) =
        fun m => eval (headsOf F (swap j s erased m)) (fun i => swap j (e i) (u i) m) t := by
      funext m
      cases r : m j <;> simp [swap,r]
    rw [d]
    apply safe_eval t (swap j s erased) (fun m {_} i => swap j (e i) (u i) m)
      _ _ (fun i => (g i).2.2)
    · intro b k
      have r : (fun m => headsOf F (swap j s erased m) b k) =
          swap j (tag F b (s b k)) (tag F b none) := by
        funext m
        cases a : m j <;> simp [swap,a,headsOf,erased]
      rw [r]
      exact origin _ _ _ _ _
    · intro m b i
      cases r : m j
      · simpa [swap,r] using hu i
      · simpa [swap,r] using h i

end Matching.Profile
