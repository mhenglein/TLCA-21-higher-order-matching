import CallbackPaid

namespace Matching.Callback

open Ground (expense)
open CompleteHead (Clean)

variable {Γ : Ctx} {a b : Ty} {d n M : Nat} {B : Labels Γ} {A : Sig}
  {t : Tm (a :: Γ) b} {Y : Batch (a :: Γ) b}

def Local : {a : Ty} → Label Γ a → Prop
  | _, .bank _ => False
  | _, .rigid _ | _, .low _ => True

def lamBatch (Y : Batch (a :: Γ) b) : Batch Γ (a ⇒ b) := fun k => .lam (Y k)

theorem Edits.lam {s : Label (a :: Γ) a} (h : Edits A (stackL B s) true n t Y)
    (p : Local s) :
    Edits A B true n (.lam t) (lamBatch Y) := by
  refine ⟨congrArg Tm.lam h.start,h.clean,fun _ u => congrArg Tm.lam (h.fixed _ u),?_⟩
  intro j l e f g
  rw [CompleteHead.Cmp]
  intro u v w
  exact h.cheaper j l _ _ (g.enter w (by cases s <;> first | trivial | exact False.elim p))

theorem Path.low_lam (u : a.order ≤ 2) (v : b.order ≤ 3)
    (p : Path A M (stackL B (.low (Nat.le_succ_of_le u))) t) : Path A M B (.lam t) := by
  obtain ⟨n,Y,w,q,r⟩ := p
  refine ⟨_,_,w.lam trivial,Sound.low ?_,?_⟩
  · intro d e i
    refine ⟨fun k => (i.trust _).real,?_⟩
    intro k le z g h
    have s := (i.more le).enter (l := .low (Nat.le_succ_of_le u)) (trusted_low g u) h trivial
    have eq : (fun j => ap (readings e (lamBatch Y) j) z) = readings (extendBy z e) Y :=
      funext (fun j => value_lam _ _ _)
    rw [eq]
    exact (q _ _ s).1 v
  · change expense t + Ground.charge a ≤ _ + (blockFee b + Ground.charge a)
    omega

theorem Path.high_lam (v : ¬(a ⇒ b).order ≤ 3)
    (p : Path A M (stackL B (.rigid a)) t) : Path A M B (.lam t) := by
  obtain ⟨n,Y,w,q,r⟩ := p
  refine ⟨_,_,w.lam trivial,Sound.high v ?_,?_⟩
  · intro d e i
    have u := i.under a
    have f := fixed_values w.fixed (extendBy (new a d) e)
    have z : Safe (List.range n) (read (readings (extendBy (new a d) e) Y)) :=
      ⟨f.map (fun _ t => congrArg (down b) t),(q _ _ u).2⟩
    have h (j : Mode) : Real (a ⇒ b) d (readings e (lamBatch Y) j) := (i.trust _).real
    have eq : (fun j => down b (ap (readings e (lamBatch Y) j) (new a d))) =
        read (readings (extendBy (new a d) e) Y) :=
      funext (fun j => congrArg (down b) (value_lam _ _ _))
    exact (quote_safe h ((congrArg (Safe _) eq).mpr z)).2
  · change expense t + Ground.charge a ≤ _ + (blockFee b + Ground.charge a)
    omega

end Matching.Callback
