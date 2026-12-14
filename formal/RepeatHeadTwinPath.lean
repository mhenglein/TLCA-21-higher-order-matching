import RepeatHeadTwinBlock

namespace Matching.RepeatHead

open Twin (Slots Test)
open Saturation (Form)
open Profile (Mask full)
open TraceCut (Trial)
open Visibility (heads)

variable {Γ : Ctx} {K : Sig} {z : Slots Γ} {q : Bool} {a : Ty} {t : Tm Γ a}
  {d n : Nat} {b : Test → Tm Γ a}

theorem Path.works (h : Path z t n) (l : Form t q) (g : Uses K t) (d : Nat) :
    WorksAt K q z d n t := by
  induction h generalizing q d with
  | stop => exact .stop _ _ _ _ _
  | left _ ih => exact (ih (q := false) (Visit.parts l).1 g.1 d).left l g.2
  | right _ ih => exact (ih (q := true) (Visit.parts l).2 g.2 d).right l g.1
  | lam _ ih =>
    cases q
    · change Head _ at l; cases l
    · change Long _ at l
      cases l with
      | lam p => exact (ih (q := true) p g d).lam
  | @block Γ z w n h _ ih =>
    have r : Long (site (takeH z h) w) := by
      cases q
      · exact .base l
      · exact l
    obtain ⟨_,y⟩ := ih (q := true) (site_form r) (site_uses g) (d+1)
    obtain ⟨_,_,u,p⟩ := propose (takeH z h) (site_form r) (site_uses g) q
    exact y.block _ u p

def Agrees (r : Trial Γ) (t u : Tm Γ a) := Conv (sub r.give t) (sub r.give u)

theorem active_set {s : Test} (r : Trial Γ) (a : Active s z (load r.give))
    (p : Proof K q z d n t b) :
    ∃ L : List Nat, L.length < heads (nf (sub r.give t)) ∧
    ∀ j, j ∉ L → ∀ v, Sees z s (except j) (b s) v → Agrees r t v := by
  have read {m v} (e : Sees z s m (b s) v) : showAt r.give (b s) m = nf (sub r.give v) := by
    rw [showAt,nf,eval_sub,e _ a]
    rfl
  obtain ⟨L,u,y⟩ := support_down r.give (b s)
  have e := read (p.all full (fun _ _ => rfl) s)
  rw [e] at u
  refine ⟨L,u,?_⟩
  intro j k v h
  have f : Profile.Keeps (except j) L :=
    fun i r => decide_eq_true (fun t => k (t.symm ▸ r))
  exact conv_iff.mpr (e.symm.trans ((y _ f).symm.trans (read h)))

end Matching.RepeatHead
