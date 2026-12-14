import SideShrink

namespace Matching.Side

open Visibility
open Matching.Callback (Batch)
open StretchOps (obs)
open Saturation (Form)

def Steady (r : Nat) (X : Batch Γ a) :=
  ∀ e : Envs Γ, Static r e → Safe a (obs e X)

/-- Each index below n gives a strict edit. All other indices
and the original mode leave the term unchanged. -/
structure Edits (A : Sig) (r n : Nat) (q : Bool) (t : Tm Γ a) (X : Batch Γ a) : Prop where
  same : X none = t
  beyond : ∀ j, n ≤ j → X (some j) = t
  clean : ∀ j, j < n → Form (X (some j)) q ∧ Uses A (X (some j)) ∧ Drops t (X (some j))
  good : Steady r X

def Offers (A : Sig) (r n : Nat) (t : Tm Γ a) := ∃ X, Edits A r n true t X

variable {Γ : Ctx} {a b : Ty} {A : Sig} {r n : Nat}
  {f : Tm Γ (a ⇒ b)} {t : Tm Γ a} {X : Batch Γ (a ⇒ b)} {Y : Batch Γ a}

theorem steady (r : Nat) (t : Tm Γ a) : Steady r (fun _ => t) :=
  fun e h => safe_term _ e h.safe

theorem idle (A : Sig) (r : Nat) (t : Tm Γ a) : Offers A r 0 t :=
  ⟨fun _ => t,rfl,fun _ _ => rfl,fun _ h => False.elim (Nat.not_lt_zero _ h),steady r t⟩

theorem Steady.app (g : Steady r X) (h : Steady r Y) :
    Steady r (fun k => .app (X k) (Y k)) :=
  fun e p => g e p _ (h e p)

theorem Edits.left (v : Edits A r n false f X) (h : Long t) (g : Uses A t) :
    Edits A r n false (.app f t) (fun k => .app (X k) t) := by
  refine ⟨congrArg (fun w => Tm.app w t) v.same,
    fun j l => congrArg (fun w => Tm.app w t) (v.beyond j l),?_,v.good.app (steady r t)⟩
  intro j l
  obtain ⟨b,u,d⟩ := v.clean _ l
  exact ⟨Head.app b h,⟨u,g⟩,d.left t⟩

theorem Edits.right (v : Edits A r n true t Y) (h : Head f) (g : Uses A f) :
    Edits A r n false (.app f t) (fun k => .app f (Y k)) := by
  refine ⟨congrArg (Tm.app f) v.same,
    fun j l => congrArg (Tm.app f) (v.beyond j l),?_,(steady r f).app v.good⟩
  intro j l
  obtain ⟨b,u,d⟩ := v.clean _ l
  exact ⟨Head.app h b,⟨g,u⟩,d.right f⟩

end Matching.Side
