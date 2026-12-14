import SelectorUseSet

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

variable {Γ Δ : Ctx} {a b : Ty} {s : Seen Γ} {e : Env Γ Δ}
  {x : Var Γ a} {p : Option (Pick a)}

theorem Ready.matched (h : Ready s e) (z : ∀ m, Conv (e m x) (value Δ p)) :
    Ready (mark s x p) e := by
  refine ⟨h.all,?_⟩
  intro c y r v j
  by_cases w : a = c ∧ x.level = y.level
  · obtain ⟨rfl,w⟩ := w
    cases Var.inj w
    rw [marked] at v
    cases v
    apply (h.all x).change
    intro m
    unfold gate
    split
    · exact .refl _
    · exact (z m).symm
  · rw [unchanged _ _ _ _ w] at v
    exact h.openAt _ _ v j

inductive Track (Γ : Ctx) : Ty → Type
  | plain {a : Ty} : Track Γ a
  | start {a t : Ty} (x : Var Γ t) (atSlot : Pick a → Pick t) : Track Γ a

def next : Track Γ (a ⇒ b) → Track Γ b
  | .plain => .plain
  | .start x f => .start x (fun p => f (.there p))

def within (s : Seen Γ) : Track Γ (a ⇒ b) → Seen Γ
  | .plain => s
  | .start x f => mark s x ((head a b).map f)

end Matching.SelectorUse
