import TwinTrials

namespace Matching.Twin

open Examples
open Counting (D)
open Ground (expense charge)

variable {Γ : Ctx} {z : Slots Γ} {w : Tm (Under Γ) A}

theorem long_offer (h : Var Γ D) : Long (offer h) :=
  .lam (.lam (.base (.app (.var _) (.base (.app (.var _) (.base (.con _)))))))

theorem long_eta (h : Var Γ D) : Long (eta h) :=
  .lam (.base (.app (.var _) (.base (.var _))))

theorem long_left (s : Var Γ S) (p : Long w) : Long (leftBody s w) :=
  .lam (.base (.app (.app (.app (.var _) (long_eta _)) (long_eta _))
    (.base (.app (.var _) p))))

theorem long_step (p : Long w) : Long (step z (.var (four z.y)) w) :=
  .base (.app (.app (.var _) (long_offer _)) (.lam (.lam
    (.base (.app (.app (.var _) (long_offer _)) (.lam (.lam
      (.base (.app (.app (.var _) (long_left _ p))
        (.lam (.base (.app (.var _) (.base (.app (.var _) (.base (.con _))))))))))))))))

theorem step_price (z : Slots Γ) (w : Tm (Under Γ) A) :
    expense (step z (.var (four z.y)) w) = expense w + 5 := by
  simp only [step,offer,eta,leftBody,rightBody,expense,charge,A,D]
  omega

theorem long_chain (ts : Script) (z : Slots Γ) :
    Long (build false ts z) ∧ expense (build false ts z) = 5 * ts.length := by
  induction ts generalizing Γ with
  | nil => exact ⟨.base (.app (.var _) (.base (.var _))),rfl⟩
  | cons t ts ih =>
    obtain ⟨p,u⟩ := ih (below z)
    refine ⟨long_step p,?_⟩
    exact (step_price z _).trans ((congrArg (· + 5) u).trans (Nat.mul_succ _ _).symm)

theorem long_original (n : Nat) : Long (original n) ∧ expense (original n) = 5 * n := by
  simpa only [original,List.length_replicate] using long_chain (List.replicate n Choice.useBoth) top

theorem equivalent (n : Nat) (z : Slots Γ) (e : Assignment Tree Γ) :
    eval rigid e (build true (List.replicate n Choice.useBoth) z) =
      eval rigid e (build false (List.replicate n Choice.useBoth) z) := by
  induction n generalizing Γ with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,build,evaluate,ih]
    rfl

theorem same (n : Nat) : Conv (filled (List.replicate n Choice.useBoth)) (original n) :=
  conv_iff.mpr (congrFun (equivalent n top reflectVars) Params.length)

end Matching.Twin
