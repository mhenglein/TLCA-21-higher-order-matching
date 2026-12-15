import LoftPlan
import LoftSmall

namespace Matching.Loft

open Profile (Mask Keeps full enable left)
open SelectorUse (Family Env)
open Saturation (Form)
open Visit (size positive both_sizes)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k j n : Nat}

open Visit (ends parts)

variable {ρ : Ren Γ Δ} {t : Tm Δ a} {v : Family Δ a} {A : Sig} {q : Bool}

theorem Plan.call (x : Var Γ (a ⇒ .atom i)) (s : Slots i a k)
    (g : gate a = true) (p : Plan A ρ (j+1) n true t v) :
    Plan A ρ j (n+1) q (.app (.var (ρ x)) t)
      (fun m => .app (if m j then .var (ρ x) else drop 0 Δ s) (v m)) := by
  obtain ⟨c⟩ := p.chain
  refine ⟨⟨.app (.test s g (.var x)) c⟩,congrArg (Tm.app (.var (ρ x))) p.original,?_⟩
  intro L
  obtain ⟨w,e,h,u,k⟩ := p.save L
  have z := Profile.left_le L j
  have one : size (Tm.var (ρ x)) = 1 := rfl
  by_cases r : j ∈ L
  · rw [ite_eq_left (show enable L j = true from decide_eq_true r)]
    rw [ite_eq_left r] at z
    exact ⟨_,(Conv.refl _).app e,ends (.base (.app (.var _) h)),⟨trivial,u⟩,
      by rw [both_sizes,both_sizes]; omega⟩
  · rw [ite_eq_right (show enable L j ≠ true from fun l => r (of_decide_eq_true l))]
    obtain ⟨b,f,l,a,y⟩ := shrink s h u
    exact ⟨b,((Conv.refl _).app e).trans f,ends l,a,by rw [both_sizes]; omega⟩

theorem Along.plan (m : @Along Γ Δ (@ρ) a t n) (l : Form t q)
    (g : Uses A t) (j : Nat) : ∃ v, Plan A ρ j n q t v := by
  induction m generalizing j q with
  | stop => exact ⟨_,Plan.stay _ _ l g⟩
  | left _ ih =>
    obtain ⟨_,p⟩ := ih (q := false) (parts l).1 g.1 j
    exact ⟨_,p.left l g.2⟩
  | right _ ih =>
    obtain ⟨_,p⟩ := ih (q := true) (parts l).2 g.2 (j+1)
    exact ⟨_,p.right l g.1⟩
  | lam _ ih =>
    cases q
    · change Head _ at l; cases l
    · change Long _ at l
      cases l with
      | lam h =>
        obtain ⟨_,p⟩ := ih (q := true) h g j
        exact ⟨_,p.lam⟩
  | call x s h _ ih =>
    obtain ⟨_,p⟩ := ih (q := true) (parts l).2 g.2 (j+1)
    exact ⟨_,p.call x s h⟩

end Matching.Loft
