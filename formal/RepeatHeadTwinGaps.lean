import RepeatHeadTwinProof

namespace Matching.RepeatHead

open Twin (Slots Test)
open Saturation (Form)

variable {Γ : Ctx} {K : Sig} {z : Slots Γ} {a b : Ty} {t : Tm Γ a}
  {f : Tm Γ (a ⇒ b)} {n d : Nat} {q : Bool}

def WorksAt (K : Sig) (q : Bool) (z : Slots Γ) (d n : Nat) (t : Tm Γ a) :=
  ∃ b, Proof K q z d n t b

theorem WorksAt.stop (K : Sig) (q : Bool) (z : Slots Γ) (d : Nat) (t : Tm Γ a) :
    WorksAt K q z d 0 t := by
  obtain ⟨b,e⟩ := unchanged_all t
  exact ⟨fun _ => b,fun _ _ _ _ _ => e _ _,by intro j a b; omega⟩

theorem WorksAt.lam {w : Tm (a :: Γ) b} (h : WorksAt K true (upSlots z a) d n w) :
    WorksAt K true z d n (.lam w) := by
  obtain ⟨b,p⟩ := h
  refine ⟨fun s => .lam (b s),?_,?_⟩
  · intro m h s e y
    exact funext fun x => p.all m h s (extend x e) y
  · intro j a b
    obtain ⟨v,u,r,k⟩ := p.edit j a b
    exact ⟨.lam v,u.lam,fun s e y => funext fun x => r s (extend x e) y,
      fun l e y => funext fun x => k l (extend x e) y⟩

theorem WorksAt.left (l : Form (.app f t) q) (g : Uses K t) (h : WorksAt K false z d n f) :
    WorksAt K q z d n (.app f t) := by
  obtain ⟨b,p⟩ := h
  obtain ⟨a,r⟩ := unchanged_all t
  refine ⟨fun s => .app (b s) a,?_,?_⟩
  · intro m h s e y
    rw [eval,eval,r,p.all m h s e y]
  · intro j x y
    obtain ⟨v,u,m,k⟩ := p.edit j x y
    refine ⟨_,u.left l g,?_,?_⟩
    · intro s e a
      rw [eval,eval,r,m s e a]
    · intro i e a
      rw [eval,eval,k i e a]

theorem WorksAt.right (l : Form (.app f t) q) (g : Uses K f) (h : WorksAt K true z d n t) :
    WorksAt K q z d n (.app f t) := by
  obtain ⟨b,p⟩ := h
  obtain ⟨a,r⟩ := unchanged_all f
  refine ⟨fun s => .app a (b s),?_,?_⟩
  · intro m h s e y
    rw [eval,eval,r,p.all m h s e y]
  · intro j x y
    obtain ⟨v,u,m,k⟩ := p.edit j x y
    refine ⟨_,u.right l g,?_,?_⟩
    · intro s e a
      rw [eval,eval,r,m s e a]
    · intro i e a
      rw [eval,eval,k i e a]

end Matching.RepeatHead
