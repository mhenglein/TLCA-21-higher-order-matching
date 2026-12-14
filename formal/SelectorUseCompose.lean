import SelectorUseVariable

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

open Saturation (Form)

variable {Γ : Ctx} {A : Sig} {a b : Ty} {s : Seen Γ}
  {q : Bool} {d n k : Nat} {f : Tm Γ (a ⇒ b)} {t : Tm Γ a}
  {r : Track Γ (a ⇒ b)} {j : Track Γ a}
  {v : Family Γ (a ⇒ b)} {u : Family Γ a}

theorem Plan.app (p : Plan A s d n false r f v)
    (z : Plan A (within s r) (d+n) k true j t u) :
    Plan A s d (n+k) false (next r) (.app f t) (fun m => .app (v m) (u m)) := by
  refine ⟨by rw [p.all,z.all],?_,?_⟩
  · intro L
    obtain ⟨a,h,c⟩ := p.save L
    obtain ⟨b,g,e⟩ := z.save L
    refine ⟨a+b,Cost.use h g,?_⟩
    rw [both_sizes,← Nat.add_assoc d n k]
    omega
  · change Checked _ _ _
    intro Δ e h
    have y : Checked s r v := p.works
    exact (y e h).more h z.works

theorem Has.lam {t : Tm (a :: Γ) b} (p : Has A true t) : Has A true (.lam t) := by
  intro s d
  obtain ⟨v,e⟩ := p (lift s) d
  refine ⟨fun m => .lam (v m),congrArg Tm.lam e.all,?_,Fits.lam e.works⟩
  intro L
  obtain ⟨w,u,g⟩ := e.save L
  exact ⟨w,Visit.Small.lam u,g⟩

theorem Has.app (l : Form (.app f t) q) (p : Has A false f) (w : Has A true t) :
    Has A q (.app f t) := by
  intro s d
  obtain ⟨u,k⟩ := p s d
  obtain ⟨v,y⟩ := w (within s (track f s)) (d+tally f s)
  exact ⟨_,(k.app y).asForm (.app (Visit.parts l).1 (Visit.parts l).2) l⟩

end Matching.SelectorUse
