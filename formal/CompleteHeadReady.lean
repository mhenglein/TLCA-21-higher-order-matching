import CompleteHeadCost

/-! Expanded terms may contain redexes. No argument position, lambda
body or outer result of function type may be missing a lambda. -/
namespace Matching.CompleteHead

def OpenEnd (strict : Bool) (a : Ty) := strict = false ∨ ∃ i, a = .atom i

def Ready : {Γ : Ctx} → {a : Ty} → Bool → Tm Γ a → Prop
  | _, a, q, .var _ | _, a, q, .con _ => OpenEnd q a
  | _, _, _, .lam t => Ready true t
  | _, a, q, .app f t => OpenEnd q a ∧ Ready false f ∧ Ready true t

variable {Γ Δ : Ctx} {a b : Ty} {q : Bool} {K : Sig} {t : Tm Γ a}

theorem relaxed (h : Ready q t) : Ready false t := by
  cases t with
  | var | con => exact Or.inl rfl
  | lam => exact h
  | app => exact ⟨Or.inl rfl,h.2⟩

theorem at_atom {i : Nat} {u : Tm Γ (.atom i)} (h : Ready false u) : Ready q u := by
  cases u with
  | var | con => exact Or.inr ⟨_,rfl⟩
  | app => exact ⟨Or.inr ⟨_,rfl⟩,h.2⟩

theorem ready (u : Tm Γ a) : (Long u → Ready true u) ∧ (Head u → Ready false u) := by
  induction u with
  | var | con =>
    constructor
    · intro l
      cases l
      exact Or.inr ⟨_,rfl⟩
    · exact fun _ => Or.inl rfl
  | lam _ ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro l
    cases l with
    | lam h => exact ih.1 h
  | app f s ih iu =>
    have g : Head (.app f s) → Ready false (.app f s) := by
      intro h
      cases h with
      | app hf hs => exact ⟨Or.inl rfl,ih.2 hf,iu.1 hs⟩
    refine ⟨?_,g⟩
    intro h
    cases h with
    | base l => exact at_atom (g l)

def Clean (K : Sig) (q : Bool) (t : Tm Γ a) := Ready q t ∧ Uses K t

theorem clean_ren (h : Clean K q t) (ρ : Ren Γ Δ) : Clean K q (ren ρ t) := by
  induction t generalizing Δ q with
  | var => exact ⟨h.1,trivial⟩
  | con => exact ⟨h.1,h.2⟩
  | lam _ ih => exact ih (q := true) h (rlift ρ)
  | app _ _ ih iu =>
    have f := ih ⟨h.1.2.1,h.2.1⟩ ρ
    have s := iu ⟨h.1.2.2,h.2.2⟩ ρ
    exact ⟨⟨h.1.1,f.1,s.1⟩,f.2,s.2⟩

theorem clean_sub (h : Clean K q t) (σ : Sub Γ Δ) (w : ∀ {c} (x : Var Γ c), Clean K false (σ x)) :
    Clean K q (sub σ t) := by
  induction t generalizing Δ q with
  | var x =>
    rcases h.1 with rfl | ⟨_,rfl⟩
    · exact w x
    · exact ⟨at_atom (w x).1,(w x).2⟩
  | con => exact ⟨h.1,h.2⟩
  | lam _ ih =>
    apply ih (q := true) h (slift σ)
    intro _ j
    cases j with
    | vz => exact ⟨Or.inl rfl,trivial⟩
    | vs j => exact clean_ren (w j) shift
  | app _ _ ih iu =>
    have f := ih ⟨h.1.2.1,h.2.1⟩ σ w
    have s := iu ⟨h.1.2.2,h.2.2⟩ σ w
    exact ⟨⟨h.1.1,f.1,s.1⟩,f.2,s.2⟩

theorem clean_beta {t : Tm (a :: Γ) b} {u : Tm Γ a} (h : Clean K true t) (g : Clean K true u) :
    Clean K q (sub (single u) t) := by
  have s : Clean K true (sub (single u) t) := by
    apply clean_sub h
    intro _ i
    cases i with
    | vz => exact ⟨relaxed g.1,g.2⟩
    | vs => exact ⟨Or.inl rfl,trivial⟩
  cases q
  · exact ⟨relaxed s.1,s.2⟩
  · exact s

end Matching.CompleteHead
