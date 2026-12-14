import SideBudget

namespace Matching.Side

open Ground (expense)
open StretchOps (Keep count Context Scale Alphabet)
open Visit (size Fixed Valid)

variable {Γ : Ctx} {a : Ty} {q : Bool}

/-- One minimum for the entire positive theory of a term.
Both the term and its replacement can be open. -/
theorem optimal (F : Frame) {A : Sig} {t : Tm Γ a} (l : Long t) (g : Uses A t) :
    ∃ u, Long u ∧ Uses A u ∧ Keep F (Fixed Γ) t u ∧ Least F A true u := by
  let ok (v : Tm Γ a) := Long v ∧ Uses A v ∧ Keep F (Fixed Γ) t v
  obtain ⟨v,e,m⟩ := CompleteHead.least size (ok := ok) ⟨t,l,g,.self _ _ _⟩
  obtain ⟨u,⟨⟨h,b,k⟩,z⟩,q⟩ := CompleteHead.least weight
    (ok := fun u => ok u ∧ size u = size v) ⟨v,e,rfl⟩
  refine ⟨u,h,b,k,?_⟩
  intro w o s y d
  have r : ok w := ⟨o,s,fun p f => Positive.transitive (k p f) (y p f)⟩
  rcases d with c|⟨c,j⟩
  · exact Nat.not_lt_of_le (m _ r) (Nat.lt_of_lt_of_eq c z)
  · exact Nat.not_lt_of_le (q _ ⟨r,c.trans z⟩) j

theorem Least.best {F : Frame} {A : Sig} {t : Tm Γ a} (h : Least F A q t) :
    Visit.Best F A q t :=
  fun u l g k => Nat.le_of_not_lt (fun e => h u l g k (.inl e))

def total (F : Frame) (M R z : Nat) :=
  Visit.bound F M (limit F M R z + 1) z

variable {F : Frame} {A : Sig} {M R i : Nat}

/-- All successful observations are preserved at once, with
no enumeration, cardinality or ordering of the trials here. -/
theorem simultaneous (s : Scope A R Γ) (m : 1 ≤ R)
    (o : Alphabet F M A) (c : Context F M Γ) (p : Scale F M (.atom i))
    {t : Tm Γ (.atom i)} (l : Long t) (g : Uses A t) :
    ∃ u, Long u ∧ Uses A u ∧ Keep F (Fixed Γ) t u ∧
      count Γ + expense u ≤ total F M R (count Γ) := by
  obtain ⟨u,h,b,k,z⟩ := optimal F l g
  have v : Valid F M A true u := ⟨o,c,p,h,b,z.best⟩
  exact ⟨u,h,b,k,Visit.width_at (enough v z s (Nat.le_refl _) m (Nat.le_refl _)) v⟩

end Matching.Side
