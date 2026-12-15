import VisitReduce

namespace Matching.Visit

open Profile
open Saturation (Form)

variable {Γ Δ Ω : Ctx} {ρ : Ren Γ Δ} {ss : List (Host Γ)}
  {p : Labels Ω} {σ : Sub Ω Δ} {η : Ren Δ Ω} {q : Bool} {d n r : Nat}
  {a b : Ty} {A : Sig} {t : Tm Δ a} {u : Tm Ω a}

theorem Plan.goRight {f : Tm Δ (a ⇒ b)} (k : Board ρ ss p σ η)
    (h : Plan A p σ n (d+1) r true t u) (l : Form (.app f t) q) (v : Uses A f) :
    Plan A p σ n d r q (.app f t) (.app (ren η f) u) := by
  constructor
  · rw [sub,k.undo]
    exact .app (.refl _) h.original
  · intro L
    obtain ⟨w,e,r,s,c,z⟩ := h.save L
    rw [change,sub,k.untouched]
    refine ⟨_,.app (.refl _) e,unite l (parts l).1 r,⟨v,s⟩,Nat.add_le_add_left c _,?_⟩
    rw [both_sizes,both_sizes]
    intro a
    have := z (Nat.le_of_add_le_add_left a)
    have := left_le L d
    omega

theorem Plan.cross {s : Host Γ} {t : Tm Δ (.atom s.i)} {x : Tm Δ s.arg}
    {u : Tm Ω s.arg} (k : Board ρ (s :: ss) p σ η)
    (h : Plan A p σ ss.length (d+1) r true x u) (v : Site A ρ s t x) :
    ∃ e, Plan A p σ (s :: ss).length d r q t e := by
  obtain ⟨j,b,g⟩ := k.listed s List.mem_cons_self
  refine ⟨.app (.var j) u,?_,?_⟩
  · rw [sub,sub,g]
    exact (Conv.app (.refl _) h.original).trans v.original
  · intro L
    obtain ⟨w,e,r,y,c,z⟩ := h.save L
    rw [change,change,b,emit,sub]
    by_cases m : d ∈ L
    · rw [ite_eq_left (show enable L d = true from decide_eq_true m),sub,g]
      obtain ⟨b,f,l,a,h⟩ := v.put w r y
      refine ⟨_,(Conv.app (.refl _) e).trans f,ends l,a,by omega,?_⟩
      intro d'
      have := z (by omega)
      have p' := left_le L d
      rw [ite_eq_left m] at p'
      rw [List.length_cons]
      omega
    · rw [ite_eq_right (show enable L d ≠ true from fun y => m (of_decide_eq_true y)),substitute_default]
      obtain ⟨b,f,l,a,h⟩ := shrink (i := s.i) (k := s.k) r y
      have := v.cheaper
      exact ⟨_,(Conv.app (.refl _) e).trans f,ends l,a,by omega,by intro; omega⟩

end Matching.Visit
