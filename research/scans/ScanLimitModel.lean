import ScanLimitModelPure
import ScanLimitModelSeed

namespace Matching.Scan.Limit

open HOM.PCP (Input reduce)
variable {C : Type} {a : Ty} {k : Nat}

/-- Row equalities suffice for the packed equation in any interpretation
of the pairing constant. This direction needs no injectivity of pairing. -/
theorem model_join (rs : List (Row a)) (c : Constants (Flat C)) (v : V C a)
    (h : ∀ r ∈ rs, eval c (extend v (noneEnv C)) r.input = eval c (noneEnv C) r.goal) :
    eval c (extend v (noneEnv C)) (left rs) = eval c (noneEnv C) (right rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have e : eval c (extend v (noneEnv C)) (sub empty r.goal) = eval c (noneEnv C) r.goal := by
      rw [eval_sub]
      congr 1
      funext _ i
      cases i
    simp only [left,right,pair,eval]
    rw [h r List.mem_cons_self,e,ih (fun x m => h x (List.mem_cons_of_mem _ m))]

theorem model_retained (m : HOM.Matching) (h : Full m)
    (s : OneWorld.Seed (frame (compile m).rhs) k)
    (u : OneWorld.valid s (compile m) = true) :
    OneWorld.retained (compile m) s = true := by
  let F := frame (compile m).rhs
  obtain ⟨v,g,d⟩ := h (F.Base 0) (model_tab F) k _ F.interp (model_ok u)
  let e : Assignment F.Base [Kind m] := extend v (noneEnv (F.Base 0))
  apply (OneWorld.retained_iff u).mpr
  refine ⟨@e, Rows.read_of_win ?_,?_⟩
  · have z : @Frame.env F [] = @noneEnv (F.Base 0) := by funext _ i; cases i
    change eval F.interp e (left (m.equations.map item)) =
      eval F.interp F.env (right (m.equations.map item))
    rw [z]
    apply model_join
    intro r j
    obtain ⟨r,w,rfl⟩ := List.mem_map.mp j
    exact d r w
  · apply (OneWorld.admits_iff u e).mp
    have y := (model_holds s (compile m) (Kind m) (mono_one _) (fun _ => v)).mpr g
    exact (Bool.and_eq_true _ _).mpr ⟨y,rfl⟩

theorem model_survives (p : Input) (h : Full (reduce p)) (k : Nat) :
    OneWorld.refutes (instanceOf p) k ≠ true := by
  intro bad
  obtain ⟨s,u,v⟩ := OneWorld.refutes_iff.mp bad
  exact Bool.false_ne_true (v.symm.trans (model_retained _ h s u))

end Matching.Scan.Limit
