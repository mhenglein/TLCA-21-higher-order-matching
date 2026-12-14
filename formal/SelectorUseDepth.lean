import SelectorUseRecall

namespace Matching.SelectorUse

open Matching.Examples Counting Recall

theorem read_once (m j : Nat) (u : Tm (stack j) A) (l : Long u)
    (w : ∀ b, read (input b j) u = word b m) (s : Seen (stack j))
    (a : ∀ x : Var (stack j) D, x.level ≤ m → s x = none) :
    tally u s = 0 := by
  induction m generalizing u s with
  | zero =>
    rw [base_word j _ l w]
    rfl
  | succ m ih =>
    obtain ⟨y,h,v,k,rfl,z⟩ := decode m j u l w
    have b : repeats s y = 0 := by simp [repeats,a y (Nat.le_of_eq h)]
    have c : atHead s y = .start y id := by
      have i : D.order = 2 := rfl
      simp [atHead,i,a y (Nat.le_of_eq h)]
    rw [tally,tally,b,Nat.zero_add,track,c]
    apply ih v k z
    intro x r
    rw [within,unchanged _ _ _ _ (fun g => by have := g.2; omega)]
    exact a x (Nat.le_succ_of_le r)

theorem lift_clear (Γ : Ctx) (a : Ty) :
    @lift Γ a clear = @clear (a :: Γ) := by
  funext _ j
  cases j <;> rfl

theorem collect_once (n j : Nat) (u : Tm (stack j) A) (l : Long u)
    (w : ∀ b, read (input b j) u = task b n j) :
    count u = 0 := by
  induction n generalizing j with
  | zero => exact read_once j j u l w clear (fun _ _ => rfl)
  | succ n ih =>
    obtain ⟨v,k,rfl⟩ := must_call n j u l w
    change 0 + tally v (lift (Γ := stack j) (a := D) clear) = 0
    rw [Nat.zero_add,lift_clear]
    exact ih (j+1) v k (advance n j v w)

theorem growing (n : Nat) :
    Solvable (instanceAt n) ∧ ¬ Live.ExistsWidth (instanceAt n) n ∧
    ∀ σ : Sub [Y] [], Solves (instanceAt n) σ → Long (σ .vz) →
      σ .vz = solution n ∧ count (σ .vz) = 0 := by
  refine ⟨(unbounded n).1,(unbounded n).2,?_⟩
  intro σ s l
  have e := unique n σ s l
  refine ⟨e,?_⟩
  rw [e]
  change tally (collect n 0) (lift (a := H) (Γ := []) clear) = 0
  rw [lift_clear]
  apply collect_once _ _ _ (collect_long _ _)
  exact fun b => Recall.build n 0 (bin b) (input b 0) rfl

end Matching.SelectorUse
