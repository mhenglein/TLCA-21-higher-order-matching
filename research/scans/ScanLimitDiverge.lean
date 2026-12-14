import ScanLimitDivergeTuple

namespace Matching.Scan.Limit

open HOM.Computability (Data Eval Effective pairCode)
open HOM.Computability.Alphabet (inputCode)
open HOM.Computability.Diagonal (selfCards)
open HOM.PCP (Input reduce Solution)

theorem matches_win {m : HOM.Matching}
    {e : Assignment (frame (compile m).rhs).Base (compile m).unknowns}
    (h : Matches m e) : Rows.Wins (compile m) e := by
  let F := frame (compile m).rhs
  let v : F.Value (Kind m) := e (.vz : Var [Kind m] (Kind m))
  have z : @Frame.env F [] = @noneEnv (F.Base 0) := by funext _ i; cases i
  have w : @extend _ _ _ v (noneEnv (F.Base 0)) = @e := by
    funext a x
    change Var [Kind m] a at x
    cases x with
    | vz => rfl
    | vs j => cases j
  change eval F.interp e (left (m.equations.map item)) =
    eval F.interp F.env (right (m.equations.map item))
  rw [← w,z]
  apply model_join
  intro r j
  obtain ⟨r,a,rfl⟩ := List.mem_map.mp j
  rw [w,← z]
  exact h r a

/-- One fixed assignment gives the demanded values even before
readback and passes all seeds, but no candidate denotes it. -/
def Escapes (p : Input) :=
  let P := instanceOf p
  ¬ Solvable P ∧ (∀ k, OneWorld.stage P k = none) ∧ ¬ LimitTest.Suffices P ∧
    ∃ e : Assignment (frame P.rhs).Base P.unknowns,
      Matches (reduce p) e ∧ Rows.Wins P e ∧ Rows.Reads P e ∧ LimitTest.Universal P e ∧
      ∀ σ : Candidate P, @values _ (frame P.rhs) σ ≠ @e

theorem model_escapes (p : Input) (h : ¬ Solution p) (v : Full (reduce p)) : Escapes p := by
  have miss : ¬ Solvable (instanceOf p) := fun s => h ((reduction p).mpr s)
  obtain ⟨e,m,k⟩ := model_fixed _ v
  have win := matches_win m
  have r := Rows.read_of_win win
  refine ⟨miss,?_,fun f => miss (f e r k),@e,m,win,r,k,?_⟩
  · intro n
    have fail : search (instanceOf p) (n+1) ≠ true := fun s => miss (search_sound s)
    simp only [OneWorld.stage,ite_eq_right fail,ite_eq_right (model_survives p v n)]
  · intro σ eq
    apply miss
    refine ⟨σ,(solves_iff_model _ _).mpr ?_⟩
    rw [eq]
    exact win

/-- Run the square search on the halting table associated with its
input. Its own description then gives a single permanent failure. -/
theorem diverges (test : Input → Nat → Nat → Bool)
    (eff : Effective (pairCode inputCode (pairCode Data.nat Data.nat)) Data.bit
      (fun z => test z.1 z.2.1 z.2.2))
    (captures : ∀ p, Full (reduce p) ↔ ∀ n k, test p n k = true) :
    ∃ d : HOM.Computability.Code,
      (∀ x, (∃ y, Eval d x y) ↔ ¬ Full (reduce (selfCards x))) ∧
      ¬ Solution (selfCards d.write) ∧ Full (reduce (selfCards d.write)) ∧
      Escapes (selfCards d.write) := by
  obtain ⟨d,s⟩ := model_self test eff captures
  obtain ⟨h,v⟩ := model_diagonal d s
  exact ⟨d,s,h,v,model_escapes _ h v⟩

end Matching.Scan.Limit
