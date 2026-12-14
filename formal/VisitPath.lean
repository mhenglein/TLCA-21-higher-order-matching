import VisitSite

namespace Matching.Visit

open Profile
open Saturation (Form)

/-- Select any subtree of visits. Unmarked applications may
retain both branches. At a marked site continue inside the chosen
child only. -/
inductive Along (A : Sig) (Γ : Ctx) :
    {Δ : Ctx} → Ren Γ Δ → {a : Ty} → Tm Δ a → List (Host Γ) → Prop
  | stop {Δ a} (ρ : Ren Γ Δ) (t : Tm Δ a) : Along A Γ ρ t []
  | left {Δ a b} {ρ : Ren Γ Δ} {f : Tm Δ (a ⇒ b)} {x : Tm Δ a} {ss} :
      Along A Γ ρ f ss → Along A Γ ρ (.app f x) ss
  | right {Δ a b} {ρ : Ren Γ Δ} {f : Tm Δ (a ⇒ b)} {x : Tm Δ a} {ss} :
      Along A Γ ρ x ss → Along A Γ ρ (.app f x) ss
  | split {Δ a b} {ρ : Ren Γ Δ} {f : Tm Δ (a ⇒ b)} {x : Tm Δ a} {ss us} :
      Along A Γ ρ f ss → Along A Γ ρ x us → Along A Γ ρ (.app f x) (ss ++ us)
  | lam {Δ a b} {ρ : Ren Γ Δ} {t : Tm (a :: Δ) b} {ss} :
      Along A Γ (fun j => .vs (ρ j)) t ss → Along A Γ ρ (.lam t) ss
  | mark {Δ} {ρ : Ren Γ Δ} {s : Host Γ} {t : Tm Δ (.atom s.i)} {x : Tm Δ s.arg} {ss} :
      Site A ρ s t x → Along A Γ ρ x ss → Along A Γ ρ t (s :: ss)

/-- Each unmarked name is copied to an ordinary variable.
A separate variable can be used for each marked host. -/
structure Board (ρ : Ren Γ Δ) (ss : List (Host Γ)) (p : Labels Ω)
    (σ : Sub Ω Δ) (η : Ren Δ Ω) : Prop where
  normal : ∀ {a} (j : Var Δ a), p (η j) = .keep
  original : ∀ {a} (j : Var Δ a), σ (η j) = .var j
  listed : ∀ s ∈ ss, ∃ j : Var Ω s.ty, p j = .drop s.i s.k ∧ σ j = ren ρ s.op

variable {Γ Δ Ω : Ctx} {ρ : Ren Γ Δ} {ss : List (Host Γ)}
  {p : Labels Ω} {σ : Sub Ω Δ} {η : Ren Δ Ω}

theorem Board.tail {s : Host Γ} (h : Board ρ (s :: ss) p σ η) : Board ρ ss p σ η :=
  ⟨h.normal,h.original,fun u m => h.listed u (List.mem_cons_of_mem _ m)⟩

theorem Board.mono {us : List (Host Γ)} (h : Board ρ ss p σ η) (m : us ⊆ ss) :
    Board ρ us p σ η :=
  ⟨h.normal,h.original,fun u g => h.listed u (m g)⟩

theorem Board.enter (h : Board ρ ss p σ η) (a : Ty) :
    Board (fun j => Var.vs (b := a) (ρ j)) ss (add p .keep) (slift σ) (rlift η) := by
  constructor
  · intro _ j; cases j
    · rfl
    · exact h.normal _
  · intro _ j; cases j
    · rfl
    · simp [rlift,slift,h.original,ren,shift]
  · intro s m
    obtain ⟨j,g,q⟩ := h.listed _ m
    exact ⟨.vs j,g,by rw [slift,q,ren_ren]; rfl⟩

end Matching.Visit
