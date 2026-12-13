import DelayedDecision

/-! At zero the direct task succeeds but the delayed task fails,
    even though the two output trees have exactly the required heads. -/
namespace Matching.Frontier.Delayed
open Examples Counting Recall

theorem forced_zero (t : Tm (stack 0) A) (l : Long t)
    (a : read (env 1 0) t = goal 1 0) (b : read (env 2 0) t = goal 2 0) :
    t = .app (.var (mainVar 0)) (.lam (.con 0)) := by
  rcases split_long l with ⟨_,_,k⟩|⟨_,p,rfl⟩|⟨y,_,_,_⟩
  · have e := (const_root k (env 1 0)).trans (const_root k (env 2 0)).symm
    rw [a,b,top,top] at e
    cases e
  · cases p with
    | @lam _ _ _ u q =>
      have e : read (env 1 1) u = .con 0 := (Code.app.inj (Code.app.inj a).2.1).2.2
      rcases split_long (j := 1) q with ⟨_,_,k⟩|⟨v,_,rfl⟩|⟨y,v,_,rfl⟩
      · rw [const_only k e]
        rfl
      · rw [main_read _ _ _ (env_main 1 1) v] at e
        cases e
      · rw [other_read _ _ _ (env_old 1 1 y) v] at e
        cases e
  · cases y with | vs v => cases v

theorem impossible : ¬Solvable (problem 0) := by
  intro h
  obtain ⟨σ,s,g⟩ := stopping (target 0) h
  have l : Long (σ (.vz : Var [Y] Y)) := (g _).1
  have outerEq : nf (sub σ lhs) = nf (target 0) := s.same_nf
  have innerEq : nf (sub σ Counting.left) = nf (target 0) := (expose 0 σ s l).same_nf
  erw [observed,target_code] at outerEq
  erw [left_nf,target_code] at innerEq
  generalize eq : σ (.vz : Var [Y] Y) = u at l outerEq innerEq
  cases l with
  | lam w =>
    rename_i t
    have d := forced_zero t w (Code.app.inj (Code.app.inj innerEq).2.1).2.2
      (Code.app.inj innerEq).2.2
    rw [d] at outerEq
    cases (Code.app.inj outerEq).2.2

theorem positive_iff (n : Nat) : Solvable (problem n) ↔ 0 < n := by
  constructor
  · intro h
    cases n with
    | zero => exact False.elim (impossible h)
    | succ => exact Nat.succ_pos _
  · exact fun p => ⟨_,success n p⟩

theorem answers (n : Nat) : decideTarget (target n) = true ↔ 0 < n :=
  (decision _).trans (positive_iff n)

end Matching.Frontier.Delayed
