import SideShape

namespace Matching.Side

open Visibility
open Matching.Callback (Batch)
open StretchOps (obs)
open Saturation (Form)

variable {Γ : Ctx} {i r n : Nat} {A : Sig}
  {t : Tm Γ (.atom i)} {X : Batch Γ (.atom i)}

theorem Edits.base (h : Edits A r n false t X) : Offers A r n t := by
  refine ⟨X,h.same,h.beyond,?_,h.good⟩
  intro j w
  obtain ⟨a,b,c⟩ := h.clean _ w
  exact ⟨Long.base a,b,c⟩

theorem Edits.pay (h : Edits A r n false t X) (k : Spine r Γ X)
    (p : Charged t) (l : Long t) (v : Uses A t) (rnk : r ≤ (initial t).order) :
    Offers A r (n+1) t := by
  refine ⟨addAt n X (remove t),h.same,?_,?_,?_⟩
  · intro j w
    rw [addAt,ite_eq_right (fun f => Nat.ne_of_gt w (Option.some.inj f))]
    exact h.beyond j (by omega)
  · intro j w
    by_cases e : j = n
    · subst j
      rw [addAt,ite_eq_left rfl]
      exact p.drop l v
    · obtain ⟨a,b,c⟩ := h.clean j (by omega)
      rw [addAt,ite_eq_right (fun f => e (Option.some.inj f))]
      exact ⟨Long.base a,b,c⟩
  · intro e g
    rw [obs_add,remove]
    have w := h.beyond n (Nat.le_refl _)
    split
    · next u => exact CompleteHead.exception (k.bare g (n := n) (w ▸ u)) _ _
    · next u =>
      have m := (p.2.resolve_left u).1
      have c := k.compare g (n := n) (by rw [w]; exact rnk) (by rw [w]; exact m)
      rw [w] at c
      exact c.2.2 rfl

end Matching.Side
