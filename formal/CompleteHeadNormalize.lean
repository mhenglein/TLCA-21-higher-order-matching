import CompleteHeadStep

namespace Matching.CompleteHead

variable {Γ : Ctx} {a : Ty} {K : Sig} {t : Tm Γ a}

def Prices (a : Ty) (pay : Rate a → Nat) :=
  ∀ {k : Nat} {u v : Rate a}, Cmp k a u v → pay u + k ≤ pay v

/-- Normalize without increasing any one chosen strict interpretation.
The interpretation may observe the result on high-order arguments. -/
theorem normalize {pay : Rate a → Nat} (mono : Prices a pay) {e : Rates Γ}
    (stable : Related e e) (h : Clean K true t) :
    ∃ u, Long u ∧ Uses K u ∧ Conv t u ∧ pay (charge e u) ≤ pay (charge e t) := by
  suffices ∀ n (v : Tm Γ a), Clean K true v → pay (charge e v) ≤ n →
      ∃ u, Long u ∧ Uses K u ∧ Conv v u ∧ pay (charge e u) ≤ pay (charge e v)
    from this _ _ h (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro v g le
    rcases step g with s | ⟨u,_,_,c⟩
    · exact ⟨v,settled_long s,g.2,.refl _,Nat.le_refl _⟩
    · have := mono (c _ _ stable)
      omega
  | succ n ih =>
    intro v g le
    rcases step g with s | ⟨w,l,conv,c⟩
    · exact ⟨v,settled_long s,g.2,.refl _,Nat.le_refl _⟩
    · have decrease := mono (c _ _ stable)
      obtain ⟨u,f,z,h,d⟩ := ih w l (by omega)
      exact ⟨u,f,z,conv.trans h,by omega⟩

/-- Minimum principle used for families of candidate substitutions. -/
theorem least {α : Type} (fee : α → Nat) {ok : α → Prop} (h : ∃ v, ok v) :
    ∃ u, ok u ∧ ∀ v, ok v → fee u ≤ fee v := by
  obtain ⟨u,g⟩ := h
  suffices ∀ n, (∃ v, ok v ∧ fee v ≤ n) → ∃ u, ok u ∧ ∀ v, ok v → fee u ≤ fee v
    from this _ ⟨_,g,Nat.le_refl _⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨v,e,p⟩
    exact ⟨v,e,fun _ _ => Nat.le_trans p (Nat.zero_le _)⟩
  | succ n ih =>
    rintro ⟨v,e,p⟩
    by_cases s : ∃ v, ok v ∧ fee v ≤ n
    · exact ih s
    · refine ⟨v,e,?_⟩
      intro w hw
      exact Nat.le_trans p (Nat.lt_of_not_ge fun le => s ⟨w,hw,le⟩)

end Matching.CompleteHead
