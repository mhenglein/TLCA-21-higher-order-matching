import CompleteHeadReady

namespace Matching.CompleteHead

variable {Γ : Ctx} {a b : Ty} {q : Bool} {K : Sig} {t : Tm Γ a}

def Settled (q : Bool) (t : Tm Γ a) := Long t ∨ q = false ∧ Head t
def Better (K : Sig) (q : Bool) (t : Tm Γ a) :=
  ∃ u, Clean K q u ∧ Conv t u ∧
    ∀ e d : Rates Γ, Related e d → Cmp 1 a (charge e u) (charge d t)

theorem finished (end' : OpenEnd q a) (h : Head t) : Settled q t := by
  rcases end' with rfl | ⟨i,rfl⟩
  · exact Or.inr ⟨rfl,h⟩
  · exact Or.inl (.base h)

theorem settled_long (h : Settled true t) : Long t := by
  rcases h with z | ⟨h,_⟩
  · exact z
  · cases h

/-- A strict improvement for every pair of related environments,
including pairs assigning functions that ignore their arguments. -/
theorem step (h : Clean K q t) : Settled q t ∨ Better K q t := by
  induction t generalizing q with
  | var => exact Or.inl (finished h.1 (.var _))
  | con => exact Or.inl (finished h.1 (.con _))
  | lam t ih =>
    rcases ih (q := true) h with e | ⟨u,g,v,c⟩
    · exact Or.inl (Or.inl (.lam (settled_long e)))
    · refine Or.inr ⟨.lam u,g,.lam v,?_⟩
      intro e d h
      rw [Cmp]
      exact fun _ _ w => c _ _ (related_more h w)
  | app f t ih iu =>
    have lf : Clean K false f := ⟨h.1.2.1,h.2.1⟩
    have lt : Clean K true t := ⟨h.1.2.2,h.2.2⟩
    rcases ih lf with sf | ⟨u,g,v,c⟩
    · rcases sf with l | ⟨_,hf⟩
      · cases l with
        | lam h' =>
          exact Or.inr ⟨_,clean_beta ⟨(ready _).1 h',lf.2⟩ lt,.beta _ _,
            fun _ _ w => cmp_beta w _ _⟩
      · rcases iu lt with st | ⟨u,g,v,c⟩
        · exact Or.inl (finished h.1.1 (.app hf (settled_long st)))
        · exact Or.inr ⟨.app f u,⟨⟨h.1.1,lf.1,g.1⟩,lf.2,g.2⟩,.app (.refl f) v,
            fun _ _ w => cmp_ap (cmp_charge w f) (c _ _ w)⟩
    · exact Or.inr ⟨.app u t,⟨⟨h.1.1,g.1,lt.1⟩,g.2,lt.2⟩,.app v (.refl t),
        fun _ _ w => cmp_ap (c _ _ w) (cmp_charge w t)⟩

end Matching.CompleteHead
