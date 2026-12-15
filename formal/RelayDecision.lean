import RelayCost
import ProfileSolve

/-! A computable width bound with no condition on the target.
Each direct parameter may satisfy a common function rank or
accept a callback taking any number of unary endomorphisms. -/
namespace Matching.Relay

open Profile (Scheme Action Funded FundedAt)
open Visibility (allowed)

def Eligible (r : Nat → Nat) (a : Ty) :=
  allowed (countFunctions r) false a ∨ ∃ i k, a = Profile.Relay i k

def Accepted (r : Nat → Nat) : Ty → Prop
  | .atom _ => True
  | .arr a b => Eligible r a ∧ Accepted r b

def Applies (P : Problem) (r : Nat → Nat) :=
  ∀ a ∈ P.unknowns, Accepted r a

variable {P : Problem} {r : Nat → Nat} {a : Ty} {b : Bool}

theorem policy (r : Nat → Nat) : ∃ A : Scheme, ∀ a, Accepted r a → FundedAt A r a := by
  have can (u : Ty) : ∃ y : Action u, Eligible r u → Funded r false y := by
    by_cases e : ∃ i k, u = Profile.Relay i k
    · obtain ⟨i,k,rfl⟩ := e
      exact ⟨.drop i k,fun _ => rfl⟩
    · exact ⟨.keep,fun v _ => v.resolve_right e⟩
  let A : Scheme := fun u => Classical.choose (can u)
  refine ⟨A,?_⟩
  intro a w
  induction a with
  | atom => trivial
  | arr a b _ ih => exact ⟨Classical.choose_spec (can a) w.1,ih w.2⟩

theorem width (h : Applies P r) (s : Solvable P) : Ground.Affordable P (budget P r) := by
  obtain ⟨A,w⟩ := policy r
  exact Positive.via_suites (fun a m => suite m (w _ (h a m))) s

def solve (P : Problem) (r : Nat → Nat) := Live.solve P (budget P r)

theorem solve_iff (h : Applies P r) : solve P r = true ↔ Solvable P := by
  refine ⟨fun p => ?_,fun s => Live.from_expense (width h s)⟩
  obtain ⟨σ,l,_⟩ := (Live.exact_width _ _).mp p
  exact ⟨σ,l⟩

def eligible (a : Ty) :=
  decide (a.order ≤ 3) || decide (a = Profile.Relay a.result (Profile.ar a))

def accepts : Ty → Bool
  | .atom _ => true
  | .arr a b => eligible a && accepts b

def guard (P : Problem) := P.unknowns.all accepts

theorem accepted (p : accepts a = true) : Accepted (fun _ => 0) a := by
  induction a with
  | atom => trivial
  | arr a b _ ih =>
    simp only [accepts,eligible,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at p
    refine ⟨?_,ih p.2⟩
    rcases p.1 with h | e
    · exact .inl ((fourth_rank _).2 h)
    · exact .inr ⟨_,_,e⟩

theorem auto (p : guard P = true) : solve P (fun _ => 0) = true ↔ Solvable P :=
  solve_iff fun _ m => accepted (List.all_eq_true.mp p _ m)

def answer? (P : Problem) := if guard P then some (solve P (fun _ => 0)) else Profile.answer? P

theorem verdict (p : answer? P = some b) : b = true ↔ Solvable P := by
  rw [answer?] at p
  split at p
  · next h => cases p; exact auto h
  · exact Profile.verdict p

theorem retains (p : Profile.answer? P = some b) : answer? P = some b := by
  rw [answer?]
  split
  · next h => exact congrArg some (Bool.eq_iff_iff.mpr ((auto h).trans (Profile.verdict p).symm))
  · exact p

theorem total (p : guard P = true) :
    ∃ b, answer? P = some b ∧ (b = true ↔ Solvable P) :=
  ⟨_,by rw [answer?,ite_eq_left p],auto p⟩

end Matching.Relay
