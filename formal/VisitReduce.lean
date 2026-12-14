import VisitBoard

namespace Matching.Visit

open Profile
open Saturation (Form)

/-- Installing the actual hosts recovers the answer. If a
mask allows fewer layers than there are sites, normalizing the
new term gives a strict decrease. -/
structure Plan (A : Sig) (p : Labels Ω) (σ : Sub Ω Δ)
    (n d r : Nat) (q : Bool) (t : Tm Δ a) (u : Tm Ω a) : Prop where
  original : Conv (sub σ u) t
  save : ∀ L, ∃ w, Conv (sub σ (change (enable L) p d u)) w ∧
    Form w q ∧ Uses A w ∧ size w ≤ size t ∧ (size t ≤ size w → n + left L r ≤ left L d)

variable {Γ Δ Ω : Ctx} {ρ : Ren Γ Δ} {ss : List (Host Γ)}
  {p : Labels Ω} {σ : Sub Ω Δ} {η : Ren Δ Ω} {q : Bool} {d n r : Nat}
  {a b : Ty} {A : Sig} {t : Tm Δ a} {u : Tm Ω a}

theorem stay (h : Board ρ ss p σ η) (l : Form t q) (v : Uses A t) :
    Plan A p σ 0 d d q t (ren η t) := by
  constructor
  · rw [h.undo]; exact .refl _
  · intro L
    rw [h.untouched]
    exact ⟨t,.refl _,l,v,Nat.le_refl _,fun _ => by simp⟩

theorem Plan.lam {t : Tm (a :: Δ) b} {u : Tm (a :: Ω) b}
    (h : Plan A (add p .keep) (slift σ) n d r true t u) :
    Plan A p σ n d r true (.lam t) (.lam u) := by
  constructor
  · exact .lam h.original
  · intro L
    obtain ⟨w,e,l,g,c,z⟩ := h.save L
    exact ⟨_,.lam e,Long.lam l,g,c,z⟩

theorem Plan.goLeft {f : Tm Δ (a ⇒ b)} {g : Tm Ω (a ⇒ b)}
    (k : Board ρ ss p σ η) (h : Plan A p σ n d r false f g)
    (l : Form (.app f t) q) (v : Uses A t) :
    Plan A p σ n d r q (.app f t) (.app g (ren η t)) := by
  constructor
  · rw [sub,k.undo]
    exact .app h.original (.refl _)
  · intro L
    obtain ⟨w,e,r,s,c,z⟩ := h.save L
    rw [change,sub,k.untouched]
    exact ⟨_,.app e (.refl _),unite l r (parts l).2,⟨s,v⟩,Nat.add_le_add_right c _,
      fun p => z (Nat.le_of_add_le_add_right (by simpa only [both_sizes] using p))⟩

end Matching.Visit
