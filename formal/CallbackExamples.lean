import CallbackDecide
import CompleteHeadExamples
import ChoicePair

namespace Matching.Callback
open Matching.Examples Counting

theorem growing (n : Nat) :
    guard (Recall.instanceAt n) = true ∧ n+1 ≤ budget (Recall.instanceAt n) ∧
    answer? (Recall.instanceAt n) = some true := by
  have p : guard (Recall.instanceAt n) = true := rfl
  have h := (auto p).mpr (Recall.unbounded n).1
  exact ⟨p,(Recall.exact_live n _).mp h,by rw [answer?,ite_eq_left p,h]⟩

theorem reentry : guard Demand.Reentry.problem = true ∧
    answer? Demand.Reentry.problem = some true := by
  have p : guard Demand.Reentry.problem = true := rfl
  exact ⟨p,by rw [answer?,ite_eq_left p,(auto p).mpr Demand.Reentry.outside.1]⟩

theorem audit_types :
    accepts (StirlingBound.X StirlingBound.Z) = false ∧
    accepts (StirlingBound.X StirlingBound.U) = false := ⟨rfl,rfl⟩

def pack (t u : Tm Γ A) : Tm Γ A := .app (.app (.con 5 : Tm Γ Binary) t) u

def pairCall (y : Tm (Choice.Rigids ++ [Choice.Want]) Choice.Duo)
    (k : Tm Choice.Rigids R) : Tm (Choice.Rigids ++ [Choice.Want]) A :=
  let η : Ren [] [Choice.Want] := fun j => nomatch j
  let ρ : Ren Choice.Rigids (Choice.Rigids ++ [Choice.Want]) :=
    rlift (rlift (rlift η))
  .app (.app (.app (.var (.vs (.vs (.vs .vz)))) y) (ren ρ k)) (ren ρ Choice.lTerm)

def positive : Problem :=
  ⟨[Choice.Want],Counting.D ⇒ Counting.D ⇒ Counting.D,
   .lam (.lam (.lam (pack (pairCall Choice.leftDuo Choice.kTerm)
     (pairCall Choice.rightDuo Choice.kAgain)))),
   .lam (.lam (.lam (pack Choice.outer Choice.inner)))⟩

theorem possible : Solvable positive := ⟨push Choice.useBoth empty,conv_iff.mpr rfl⟩

abbrev Ask := Choice.Duo ⇒ Counting.D

def compareBoth : Tm [Ask] Counting.D :=
  .lam (pack (.app (.app (.var (.vs .vz)) Choice.leftDuo) (.var .vz))
    (.app (.app (.var (.vs .vz)) Choice.rightDuo) (.var .vz)))

def deny : Tm [] Counting.D := .lam (pack (.var .vz) (.app (.con 1 : Tm _ Counting.D) (.var .vz)))

def negative : Problem := ⟨[Ask],Counting.D,compareBoth,deny⟩

theorem impossible_case : ¬ Solvable negative := by
  rintro ⟨σ,h⟩
  have eq := h.same_nf
  change nf (sub σ compareBoth) = nf deny at eq
  unfold nf at eq
  erw [eval_sub] at eq
  let x : Spine := fun _ => .var 0
  let t : Tm [] Ask := σ .vz
  change Code.lam (.app A (.app A (.con 5) (Choice.mean t Choice.Y x 1))
    (Choice.mean t Choice.Z x 1)) = Code.lam (.app A (.app A (.con 5) (.var 0))
      (.app A (.con 1) (.var 0))) at eq
  have p := (Code.app.inj (Code.lam.inj eq))
  have k := Choice.through (n := 1) (m := 0) (Q := Choice.Mark 1 0)
    t reflectVars reflectVars (fun j => nomatch j)
  have q : Choice.mean t Choice.Z x 1 = .var 0 :=
    k _ _ Choice.duo x x (fun r => r) (Code.app.inj p.2.1).2.2
  cases q.symm.trans p.2.2

theorem pair :
    Choice.Want.order = 5 ∧ Ask.order = 5 ∧
    CompleteHead.guard positive CompleteHead.flat = false ∧
    CompleteHead.guard negative CompleteHead.flat = false ∧
    Relay.guard positive = false ∧ Relay.guard negative = false ∧
    guard positive = true ∧ guard negative = true ∧
    answer? positive = some true ∧ answer? negative = some false := by
  have y : guard positive = true := rfl
  have n : guard negative = true := rfl
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,y,n,?_,?_⟩
  · rw [answer?,ite_eq_left y,(auto y).mpr possible]
  · rw [answer?,ite_eq_left n,Bool.eq_false_iff.mpr (fun e => impossible_case ((auto n).mp e))]

end Matching.Callback
