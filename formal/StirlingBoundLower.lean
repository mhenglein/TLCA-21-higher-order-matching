import StirlingBoundEnvironments
import StirlingBoundSizes

/-!
Every candidate allowed in Definition 2.3, including one with extra rigid
constants, has a single bounded description that works in both runs.
No bound on the number of occurrences or the size of the inputs is used.
-/
namespace Matching.StirlingBound
noncomputable section

variable {I : Type} {Γ : Ctx} {A a : Ty} {p : Experiment I A}

theorem three_body {g : Tm Γ (Probe a)} (h : Long g) :
    ∃ t, Long t ∧ g = bindThree t := by
  obtain ⟨g₁,l₁,rfl⟩ := open_lam h
  obtain ⟨g₂,l₂,rfl⟩ := open_lam l₁
  obtain ⟨t,lt,rfl⟩ := open_lam l₂
  exact ⟨t,lt,rfl⟩

theorem seven_body {g : Tm Γ Q} (h : Long g) : ∃ t, Long t ∧ g = bindSeven t := by
  obtain ⟨g₁,l₁,rfl⟩ := open_lam h
  obtain ⟨g₂,l₂,rfl⟩ := open_lam l₁
  obtain ⟨g₃,l₃,rfl⟩ := open_lam l₂
  obtain ⟨g₄,l₄,rfl⟩ := open_lam l₃
  obtain ⟨t,lt,rfl⟩ := three_body l₄
  exact ⟨t,lt,rfl⟩

theorem ground_args {t : Tm Γ o} {f : Tm Γ B} (h : PrefixOf t f) :
    ∃ a b, Long a ∧ Long b ∧ t = branch f a b := by
  obtain ⟨a,u,h⟩ := more h
  obtain ⟨b,v,h⟩ := more h
  exact ⟨a,b,u,v,finish h⟩

/-- A single translation, independent of all supplied values, covers every
    long term. In particular the G (or G') argument can call y again. -/
theorem translate (ready : Ready p) (d : Nat) (t : Tm Γ o) (ok : Legal A Γ)
    (lt : Long t) (le : tiles t ≤ d) (r : Index Γ) :
    ∃ b : Body I, b.cost ≤ d ∧ Agrees p r t b := by
  induction d using Nat.strongRecOn generalizing Γ with
  | ind d ih =>
    have recBody {Δ : Ctx} (u : Tm Δ o) (l : Long u) (ctx : Legal A Δ) (q : Index Δ)
        (small : tiles u < d) : ∃ b : Body I, b.cost ≤ tiles u ∧ Agrees p q u b :=
      ih _ small u ctx l (Nat.le_refl _) q
    cases lt with
    | base head =>
      rcases origin head .done with ⟨_,_,z⟩ | ⟨_,i,z⟩
      · rcases rigid_cases z with ⟨b,h⟩ | ⟨u,l,rfl⟩
        · exact ⟨.tip (.given (.val b)),Nat.zero_le _,fun _ _ s _ => h s⟩
        · rw [tiles] at le
          obtain ⟨b,hb,v⟩ := recBody u l ok r (by omega)
          exact ⟨b,by omega,fun _ _ _ h => v _ _ _ h⟩
      cases ok i with
      | val =>
        rw [finish z]
        exact ⟨_,Nat.zero_le _,agree_val i⟩
      | bit =>
        obtain ⟨a,b,la,lb,rfl⟩ := ground_args z
        simp only [branch,tiles] at le
        obtain ⟨l,hl,vl⟩ := recBody a la ok r (by omega)
        obtain ⟨g,hg,vg⟩ := recBody b lb ok r (by omega)
        refine ⟨_,?_,agree_bit i vl vg⟩
        simp only [Body.cost,dummy]; omega
      | low =>
        obtain ⟨q,lq,z⟩ := more z
        obtain ⟨u,lu,rfl⟩ := seven_body lq
        obtain ⟨a,b,la,lb,rfl⟩ := ground_args z
        simp only [branch,tiles,bindSeven] at le
        obtain ⟨v,hv,vv⟩ := recBody u lu (legal_seven ok) (sevenIndex r) (by omega)
        obtain ⟨l,hl,vl⟩ := recBody a la ok r (by omega)
        obtain ⟨g,hg,vg⟩ := recBody b lb ok r (by omega)
        refine ⟨_,?_,agree_low i vv vl vg⟩
        rw [Body.cost]; omega
      | high =>
        obtain ⟨q,lq,z⟩ := more z
        obtain ⟨u,lu,rfl⟩ := three_body lq
        obtain ⟨a,b,la,lb,rfl⟩ := ground_args z
        simp only [branch,tiles,bindThree] at le
        obtain ⟨v,hv,vv⟩ := recBody u lu (legal_three ok .low) (three r) (by omega)
        obtain ⟨l,hl,vl⟩ := recBody a la ok r (by omega)
        obtain ⟨g,hg,vg⟩ := recBody b lb ok r (by omega)
        refine ⟨_,?_,agree_high i vv vl vg⟩
        rw [Body.cost]; omega
      | ask =>
        obtain ⟨q,lq,z⟩ := more z
        obtain ⟨u,lu,rfl⟩ := three_body lq
        obtain rfl := finish z
        simp only [tiles,bindThree] at le
        obtain ⟨v,hv,vv⟩ := recBody u lu (legal_three ok ready.legal) (three r) (by omega)
        refine ⟨_,?_,agree_ask ready i vv⟩
        simp only [Body.cost,dummy]; omega

def initial (A : Ty) : Index [Y A] := fun _ => 0

theorem initial_valid (p : Experiment I A) (f : (I → Bool) → Bool) :
    Valid p f (initial A) [.ask] (extend (eval model vacant (test p f)) vacant) := by
  intro a i
  cases i with
  | vz => exact .ask
  | vs x => cases x

theorem small_equal (ready : Ready p) (d : Nat) (H : I → Bool)
    (miss : Avoids p.tests d H) (t : Tm [] (X A)) (l : Long t) (h : tiles t ≤ d) :
    eval model vacant (.app t (test p star)) =
      eval model vacant (.app t (test p (changed H))) := by
  obtain ⟨u,lu,rfl⟩ := open_lam l
  have ok : Legal A [Y A] := legal_cons (by intro _ x; cases x) .ask
  obtain ⟨b,hb,v⟩ := translate ready d u ok lu h (initial A)
  exact (v _ _ _ (initial_valid p star)).trans
    ((nested p.tests d H miss b hb [.ask]).trans (v _ _ _ (initial_valid p (changed H))).symm)

theorem lower (ready : Ready p) (d : Nat) (H : I → Bool) (miss : Avoids p.tests d H)
    (t : Tm [] (X A)) (sol : Solution p H t) : d < tiles t := by
  obtain ⟨l,h,k⟩ := sol
  apply Nat.lt_of_not_ge
  intro le
  have bad := small_equal ready d H miss t l le
  rw [h.semantic model vacant,k.semantic model vacant,model_goal,model_goal] at bad
  contradiction

/-- Both inputs and both goals are closed long terms, the same answer works
    twice, and *every* closed long solution is larger than d. -/
def Exceeds (p : Experiment I A) (d : Nat) :=
  ∃ H, Long (test p star) ∧ Long (test p (changed H)) ∧
    Long (goal (Γ := []) p.wrap false) ∧ Long (goal (Γ := []) p.wrap true) ∧
    Solution p H (witness p H) ∧ ∀ t, Solution p H t → d < tiles t

theorem exceeds (ready : Ready p) (d : Nat) (h : ∃ H, Avoids p.tests d H) :
    Exceeds p d := by
  obtain ⟨H,miss⟩ := h
  exact ⟨H,test_long _ _,test_long _ _,goal_long _ _,goal_long _ _,solved p H,
    lower ready d H miss⟩

theorem seven_lower : Exceeds orderSeven (2^28) := exceeds seven_ready _ avoid_seven

theorem nine_lower : Exceeds orderNine (scale (countRows 32)) := exceeds nine_ready _ avoid_nine

end
end Matching.StirlingBound
