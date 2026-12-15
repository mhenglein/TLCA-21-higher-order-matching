import RepeatHeadUnder

/-! A repeated head consumes exactly one index. At this point
the corresponding unary input comes straight from the table. -/
namespace Matching.RepeatHead

open Profile (Mask full enable left left_le)
open Saturation (Form)
open Visit (size)
open Star (U)

variable {Γ : Ctx} {A : Sig} {s : Seen Γ} {d n i : Nat} {q : Bool}
  {t : Tm Γ (.atom i)} {u : Patch Γ (.atom i)} {x : Var Γ (U i)}

def again (x : Var Γ (U i)) (d : Nat) (u : Patch Γ (.atom i)) : Patch Γ (.atom i) where
  edit m := if m d then .app (.var x) (u.edit m) else u.edit m
  out m e w := w x d (u.out m e w)

theorem Plan.again (h : s x) (p : Plan A s (d+1) n true t u) :
    Plan A s d (1+n) q (.app (.var x) t) (RepeatHead.again x d u) := by
  constructor
  · simp only [RepeatHead.again,p.all,full,ite_true]
  · intro L
    obtain ⟨l,g,j⟩ := p.save L
    have b := left_le L d
    rw [Nat.add_assoc d 1 n] at j
    dsimp only [RepeatHead.again]
    rw [Visit.both_sizes,show size (.var x) = 1 from rfl]
    by_cases k : d ∈ L
    · rw [ite_eq_left k] at b
      rw [ite_eq_left (show enable L d = true from decide_eq_true k)]
      refine ⟨Visit.ends (.base (.app (.var _) l)),⟨trivial,g⟩,?_⟩
      rw [Visit.both_sizes,show size (.var x) = 1 from rfl]
      omega
    · rw [ite_eq_right k] at b
      rw [ite_eq_right (show enable L d ≠ true from fun y => k (of_decide_eq_true y))]
      exact ⟨Visit.ends l,g,by omega⟩
  · intro m e w b
    have v : Fits s (d+1) n m e w :=
      fun y k j l r => b y k j (by omega) (by omega)
    have a := b x h d (Nat.le_refl _) (by omega)
    dsimp only [RepeatHead.again]
    rw [a,p.agree _ _ _ v]
    cases m d <;> rfl
  · intro _ e w r b
    exact Built.app (a := .atom i) (b := .atom i) (b x d) (p.make e w r b)

end Matching.RepeatHead
