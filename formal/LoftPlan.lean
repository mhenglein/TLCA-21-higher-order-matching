import LoftSupport

namespace Matching.Loft

open Profile (Mask Keeps full enable left)
open SelectorUse (Family Env)
open Saturation (Form)
open Visit (size positive both_sizes)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k j n : Nat}

open Visit (ends parts unite)

structure Plan (A : Sig) (ρ : Ren Γ Δ) (j n : Nat) (q : Bool) (t : Tm Δ a)
    (v : Family Δ a) : Prop where
  chain : Nonempty (Chain Γ ρ j v)
  original : v full = t
  save : ∀ L, ∃ w, Conv (v (enable L)) w ∧ Form w q ∧ Uses A w ∧ size w + n ≤ size t + left L j

variable {ρ : Ren Γ Δ} {t : Tm Δ a} {v : Family Δ a} {A : Sig} {q : Bool}

theorem Plan.stay (ρ : Ren Γ Δ) (j : Nat) (l : Form t q) (g : Uses A t) :
    Plan A ρ j 0 q t (fun _ => t) :=
  ⟨⟨.still t⟩,rfl,fun _ => ⟨t,.refl _,l,g,Nat.le_add_right _ _⟩⟩

theorem Plan.lam {t : Tm (a :: Δ) b} {v : Family (a :: Δ) b}
    (p : Plan A (fun x => .vs (ρ x)) j n true t v) :
    Plan A ρ j n true (.lam t) (fun m => .lam (v m)) := by
  obtain ⟨s⟩ := p.chain
  refine ⟨⟨.lam s⟩,congrArg Tm.lam p.original,?_⟩
  intro L
  obtain ⟨w,e,h,g,c⟩ := p.save L
  exact ⟨_,.lam e,Long.lam h,g,c⟩

theorem Plan.left {f : Tm Δ (a ⇒ b)} {x : Family Δ (a ⇒ b)}
    (p : Plan A ρ j n false f x) (l : Form (.app f t) q) (g : Uses A t) :
    Plan A ρ j n q (.app f t) (fun m => .app (x m) t) := by
  obtain ⟨s⟩ := p.chain
  refine ⟨⟨.app s (.still t)⟩,congrArg (fun f => Tm.app f t) p.original,?_⟩
  intro L
  obtain ⟨w,e,h,u,c⟩ := p.save L
  exact ⟨_,e.app (.refl _),unite l h (parts l).2,⟨u,g⟩,by rw [both_sizes,both_sizes]; omega⟩

theorem Plan.right {f : Tm Δ (a ⇒ b)}
    (p : Plan A ρ (j+1) n true t v) (l : Form (.app f t) q) (g : Uses A f) :
    Plan A ρ j n q (.app f t) (fun m => .app f (v m)) := by
  obtain ⟨s⟩ := p.chain
  refine ⟨⟨.app (.still f) s⟩,congrArg (Tm.app f) p.original,?_⟩
  intro L
  obtain ⟨w,e,h,u,c⟩ := p.save L
  exact ⟨_,(Conv.refl _).app e,unite l (parts l).1 h,⟨g,u⟩,by
    rw [both_sizes,both_sizes]; have := Profile.left_le L j; omega⟩

end Matching.Loft
