import StirlingBoundArithmetic
import StirlingBoundBeta
import StirlingBoundTermination

/-!
Theorem 9.11, restricted to two positive equations at one atom.
The order-seven instance disproves the numerical estimate. The order-nine
instance has positive right size and also exceeds the larger allowance.
Nothing here concerns decidability or any other small-model theorem.
-/
namespace Matching.StirlingBound
noncomputable section

/-- Ordinary beta equality. Binding uses de Bruijn indices, hence alpha
    renaming needs no extra rule. We do not use eta in this relation. -/
inductive BetaEq : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a → Prop where
  | refl (t : Tm Γ a) : BetaEq t t
  | symm {t u : Tm Γ a} : BetaEq t u → BetaEq u t
  | trans {s t u : Tm Γ a} : BetaEq s t → BetaEq t u → BetaEq s u
  | app {f g : Tm Γ (a ⇒ b)} {s t : Tm Γ a} : BetaEq f g → BetaEq s t →
      BetaEq (.app f s) (.app g t)
  | lam {t u : Tm (a :: Γ) b} : BetaEq t u → BetaEq (.lam t) (.lam u)
  | beta (t : Tm (a :: Γ) b) (s : Tm Γ a) :
      BetaEq (.app (.lam t) s) (sub (single s) t)

variable {Γ : Ctx} {a A : Ty} {I : Type} {p : Experiment I A} {H : I → Bool}

theorem BetaEq.conv {t u : Tm Γ a} (e : BetaEq t u) : Conv t u := by
  induction e with
  | refl => exact .refl _
  | symm _ h => exact .symm h
  | trans _ _ h k => exact .trans h k
  | app _ _ h k => exact .app h k
  | lam _ h => exact .lam h
  | beta => exact .beta _ _

theorem Reduces.betaEq {t u : Tm [] a} (e : Reduces t u) : BetaEq t u := by
  induction e with
  | refl => exact .refl _
  | beta => exact .beta _ _
  | app _ _ h k => exact .app h k
  | trans _ _ h k => exact .trans h k

/-- The two equations of Definition 2.3, restricted to the single base
    type in the article. There is no forbidden constant in either pair. -/
def SourceSolution (p : Experiment I A) (H : I → Bool) (t : Tm [] (X A)) :=
  Single t ∧ Long t ∧ BetaEq (.app t (test p star)) (goal p.wrap false) ∧
    BetaEq (.app t (test p (changed H))) (goal p.wrap true)

theorem source_included {t : Tm [] (X A)} (s : SourceSolution p H t) : Solution p H t :=
  ⟨s.2.1,s.2.2.1.conv,s.2.2.2.conv⟩

theorem source_witness (one : OneAtom p) (H : I → Bool) : SourceSolution p H (witness p H) :=
  ⟨single_witness one H,witness_long _ _,(beta_pair _ _).1.betaEq,(beta_pair _ _).2.betaEq⟩

/-- This covers any natural-valued interpretation of "smallest", including
    total tree size, number of non-leaf tiles and longest-branch size. -/
def Smallest (p : Experiment I A) (H : I → Bool) (weight : Tm [] (X A) → Nat)
    (t : Tm [] (X A)) :=
  SourceSolution p H t ∧ ∀ u, SourceSolution p H u → weight t ≤ weight u

theorem minimum (one : OneAtom p) (H : I → Bool) (weight : Tm [] (X A) → Nat) :
    ∃ t, Smallest p H weight t := by
  suffices ∀ n, ∀ t, SourceSolution p H t → weight t = n → ∃ u, Smallest p H weight u from
    this _ _ (source_witness one H) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t h e
    by_cases k : ∃ u, SourceSolution p H u ∧ weight u < n
    · obtain ⟨u,l,lt⟩ := k
      exact ih _ lt u l rfl
    · exact ⟨t,h,fun u l => e.symm ▸ Nat.le_of_not_gt (fun h' => k ⟨u,l,h'⟩)⟩

def estimate (p : Experiment I A) (n : Nat) (H : I → Bool) (t : Tm [] (X A)) :=
  printed (alpha p) n (Game.plays p H t).length (delta p)

def adjusted (p : Experiment I A) (n : Nat) (H : I → Bool) (t : Tm [] (X A)) :=
  larger (alpha p) n (Game.plays p H t).length (delta p)

/-- Source hypotheses plus non-vacuous failure for every size minimizer.
    The stronger lower bound covers even the larger class of Conv answers. -/
structure Failure (p : Experiment I A) (n δ D : Nat) (H : I → Bool) : Prop where
  order : (X A).order = 2*n+1
  arity : alpha p = 7
  right : delta p = δ
  free : ∀ b, binders (goal (Γ := []) p.wrap b) = 0
  lhs₀ : Single (test p star) ∧ Long (test p star)
  lhs₁ : Single (test p (changed H)) ∧ Long (test p (changed H))
  rhs : ∀ b, Single (goal (Γ := []) p.wrap b) ∧ Long (goal (Γ := []) p.wrap b)
  plays : ∀ t, Long t → (Game.plays p H t).length = 2
  witnessOk : SourceSolution p H (witness p H)
  every : ∀ t, Solution p H t → D < tiles t
  numerical : ∀ t, estimate p n H t < D
  smallest : ∀ weight, ∃ t, Smallest p H weight t ∧ estimate p n H t < tiles t

theorem failure (one : OneAtom p) {n δ D : Nat}
    (dims : (X A).order = 2*n+1 ∧ alpha p = 7 ∧ delta p = δ)
    (lo : ∀ t, Solution p H t → D < tiles t)
    (num : ∀ {k}, k ≤ 2 → printed 7 n k δ < D) : Failure p n δ D H := by
  have arith (t : Tm [] (X A)) : estimate p n H t < D := by
    rw [estimate,dims.2.1,dims.2.2]
    exact num (Game.play_bound _ _ _)
  refine ⟨dims.1,dims.2.1,dims.2.2,no_forbidden _,⟨single_test one _,test_long _ _⟩,
    ⟨single_test one _,test_long _ _⟩,fun _ => ⟨single_goal _ _,goal_long _ _⟩,
    Game.play_count p H,source_witness one H,lo,arith,?_⟩
  intro w
  obtain ⟨t,h⟩ := minimum one H w
  exact ⟨t,h,Nat.lt_trans (arith t) (lo t (source_included h.1))⟩

theorem estimate_seven (H : HRow) (t : Tm [] (X Z)) (l : Long t) :
    estimate orderSeven 3 H t = 2^24 := by
  rw [estimate,dimensions_seven.2.1,dimensions_seven.2.2,Game.play_count _ _ _ l]
  exact printed_seven

theorem estimate_nine (H : URow → Bool) (t : Tm [] (X U)) (l : Long t) :
    estimate orderNine 4 H t = printed 7 4 2 2 ∧
    adjusted orderNine 4 H t = larger 7 4 2 2 := by
  rw [estimate,adjusted,dimensions_nine.2.1,dimensions_nine.2.2,Game.play_count _ _ _ l]
  exact ⟨rfl,rfl⟩

theorem order_seven_counterexample : ∃ H, Failure orderSeven 3 0 (2^28) H := by
  obtain ⟨H,_,_,_,_,_,lo⟩ := seven_lower
  exact ⟨H,failure one_seven dimensions_seven lo seven_small⟩

theorem positive_counterexample :
    ∃ H, Failure orderNine 4 2 (scale (countRows 32)) H ∧
      ∀ t, Solution orderNine H t → adjusted orderNine 4 H t < tiles t := by
  obtain ⟨H,_,_,_,_,_,lo⟩ := nine_lower
  refine ⟨H,failure one_nine dimensions_nine lo (fun h => (nine_small h).1),?_⟩
  intro t s
  apply Nat.lt_trans _ (lo t s)
  rw [adjusted,dimensions_nine.2.1,dimensions_nine.2.2]
  exact (nine_small (Game.play_bound _ _ _)).2

/-- Even the restriction of the printed assertion to this family is false. -/
theorem printed_fails (weight : Tm [] (X Z) → Nat) :
    ¬ (∀ H t, Smallest orderSeven H weight t → tiles t ≤ estimate orderSeven 3 H t) := by
  obtain ⟨H,k⟩ := order_seven_counterexample
  obtain ⟨t,m,h⟩ := k.smallest weight
  exact fun bound => Nat.not_le.mpr h (bound H t m)

theorem positive_fails (weight : Tm [] (X U) → Nat) :
    ∃ H t, Smallest orderNine H weight t ∧
      estimate orderNine 4 H t < tiles t ∧ adjusted orderNine 4 H t < tiles t := by
  obtain ⟨H,k,adjust⟩ := positive_counterexample
  obtain ⟨t,m,h⟩ := k.smallest weight
  exact ⟨H,t,m,h,adjust t (source_included m.1)⟩

/-- These versions only use the bound on p. They also read the size on
    the saturated tree itself, independently of how the game was coded. -/
theorem seven_any_count :
    ∃ H, SourceSolution orderSeven H (witness orderSeven H) ∧
      ∀ t, Solution orderSeven H t → ∀ k ≤ 2,
        printed (alpha orderSeven) 3 k (delta orderSeven) < Game.branchSize (Game.arena t) := by
  obtain ⟨H,c⟩ := order_seven_counterexample
  refine ⟨H,c.witnessOk,?_⟩
  intro t s k h
  rw [Game.arena_size,c.arity,c.right]
  exact Nat.lt_trans (seven_small h) (c.every t s)

theorem nine_any_count :
    ∃ H, SourceSolution orderNine H (witness orderNine H) ∧
      ∀ t, Solution orderNine H t → ∀ k ≤ 2,
        max (printed (alpha orderNine) 4 k (delta orderNine))
          (larger (alpha orderNine) 4 k (delta orderNine)) < Game.branchSize (Game.arena t) := by
  obtain ⟨H,c,_⟩ := positive_counterexample
  refine ⟨H,c.witnessOk,?_⟩
  intro t s k h
  rw [Game.arena_size,c.arity,c.right]
  exact Nat.lt_trans (Nat.max_lt.mpr (nine_small h)) (c.every t s)

end
end Matching.StirlingBound
