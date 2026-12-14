import VisitPad

namespace Matching.Visit

open Profile
open Saturation (Form)

variable {Γ Δ Ω : Ctx} {ρ : Ren Γ Δ} {ss : List (Host Γ)}
  {p : Labels Ω} {σ : Sub Ω Δ} {η : Ren Δ Ω} {q : Bool} {d n : Nat}
  {a b : Ty} {A : Sig} {t : Tm Δ a} {u : Tm Ω a}

theorem Along.plan (h : @Along A Γ Δ (@ρ) a t ss) (k : Board ρ ss p σ η)
    (l : Form t q) (g : Uses A t) (d : Nat) :
    ∃ r u, Plan A p σ ss.length d r q t u := by
  induction h generalizing Ω d q with
  | stop => exact ⟨_,_,stay k l g⟩
  | left _ ih =>
    obtain ⟨_,_,e⟩ := ih k (q := false) (parts l).1 g.1 d
    exact ⟨_,_,e.goLeft k l g.2⟩
  | right _ ih =>
    obtain ⟨_,_,e⟩ := ih k (q := true) (parts l).2 g.2 (d+1)
    exact ⟨_,_,e.goRight k l g.1⟩
  | split _ _ ih iu =>
    obtain ⟨r,f,e⟩ := ih (k.mono (List.subset_append_left _ _)) (q := false) (parts l).1 g.1 d
    obtain ⟨z,u,w⟩ := iu (k.mono (List.subset_append_right _ _)) (q := true) (parts l).2 g.2
      (d+1+(r-(d+1)))
    rw [List.length_append]
    exact ⟨_,_,Plan.pair l e w⟩
  | lam _ ih =>
    cases q
    · change Head _ at l; cases l
    · change Long _ at l
      cases l with
      | lam r =>
        obtain ⟨_,_,e⟩ := ih (k.enter _) (q := true) r g d
        exact ⟨_,_,e.lam⟩
  | mark site _ ih =>
    obtain ⟨_,_,e⟩ := ih k.tail (q := true) site.form site.allowed (d+1)
    exact ⟨_,e.cross k site⟩

abbrev sameΓ : Ren Γ Γ := fun j => j

theorem packet {ss : List (Host Γ)} {t : Tm Γ a}
    (h : Along A Γ sameΓ t ss) (l : Long t) (g : Uses A t) :
    ∃ (Ω : Ctx) (p : Labels Ω) (σ : Sub Ω Γ) (u : Tm Ω a) (r : Nat),
      Plan A p σ ss.length 0 r true t u := by
  obtain ⟨Ω,p,σ,η,k⟩ := exists_board sameΓ ss
  obtain ⟨_,_,e⟩ := h.plan k (q := true) l g 0
  exact ⟨_,p,σ,_,_,e⟩

end Matching.Visit
