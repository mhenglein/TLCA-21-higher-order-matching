import ProfileBound
import CellDecision

/-! A sufficient computable width bound for matching. All rigid heads
are unrestricted. The alternative to an ordinary ranked parameter
is a relay at an atom with shallow reachable observations. -/
namespace Matching.Profile

open CallCode
open OrderWord (ht)
open Visibility (allowed)

def Eligible (D : Closed) (r : Nat → Nat) (a : Ty) :=
  allowed (countFunctions r) false a ∨ ∃ i k, a = Relay i k ∧ Low D i

def Accepted (D : Closed) (r : Nat → Nat) : Ty → Prop
  | .atom _ => True
  | .arr a b => Eligible D r a ∧ Accepted D r b

def Applies (P : Problem) (r : Nat → Nat) :=
  ∀ a ∈ P.unknowns, Accepted (CallFocus.target P) r a

variable {P : Problem} {r : Nat → Nat} {D : Closed} {a : Ty} {b : Bool}

theorem policy (D : Closed) (r : Nat → Nat) :
    ∃ A : Scheme, (∀ b, Permitted D (A b)) ∧
      ∀ a, Accepted D r a → FundedAt A r a := by
  have can (u : Ty) : ∃ y : Action u, Permitted D y ∧ (Eligible D r u → Funded r false y) := by
    by_cases e : ∃ i k, u = Relay i k ∧ Low D i
    · obtain ⟨i,k,rfl,l⟩ := e
      exact ⟨.drop i k,l,fun _ => rfl⟩
    · exact ⟨.keep,trivial,fun v _ => v.resolve_right e⟩
  let A : Scheme := fun u => Classical.choose (can u)
  refine ⟨A,fun u => (Classical.choose_spec (can u)).1,?_⟩
  intro a w
  induction a with
  | atom => trivial
  | arr a b _ ih => exact ⟨(Classical.choose_spec (can a)).2 w.1,ih w.2⟩

theorem width (h : Applies P r) (s : Solvable P) :
    Ground.Affordable P (budget P r) := by
  obtain ⟨A,ok,w⟩ := policy (CallFocus.target P) r
  exact afford ok (fun a m => w _ (h a m)) s

def solve (P : Problem) (r : Nat → Nat) := Live.solve P (budget P r)

theorem solve_iff (h : Applies P r) : solve P r = true ↔ Solvable P := by
  refine ⟨fun p => ?_,fun s => Live.from_expense (width h s)⟩
  obtain ⟨σ,l,_⟩ := (Live.exact_width _ _).mp p
  exact ⟨σ,l⟩

def levels (i j : Nat) : Code → Bool
  | c@(.app a f x) => (i != j || decide (ht c ≤ 2)) && levels i j f && levels i a.result x
  | .lam t => levels i j t
  | _ => true

theorem levels_low {i j n : Nat} {c : Code} (p : levels i j c = true) :
    Low (focus j n c) i := by
  have go {r m : Nat} {t : Code} (h : Reach j n c r m t) : levels i r t = true := by
    induction h with
    | here => exact p
    | body _ ih => exact ih
    | right _ ih => rw [levels] at ih; exact (Bool.and_eq_true _ _).mp ih |>.2
    | left _ ih =>
      rw [levels] at ih
      exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ih).1).2
  intro m t h
  have w := go h
  cases t with
  | var | con => exact .inl (show 1 ≤ 2 by decide)
  | lam _ => exact .inr ⟨_,rfl⟩
  | app _ _ _ =>
    simp only [levels,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at w
    exact .inl w.1.1

def ar (a : Ty) := match a with
  | .atom _ => 0
  | .arr w _ => w.arity

def eligible (P : Problem) (a : Ty) :=
  decide (a.order ≤ 3) ||
    (decide (a = Relay a.result (ar a)) && levels a.result P.result.result (nf P.rhs))

def accepts (P : Problem) : Ty → Bool
  | .atom _ => true
  | .arr a b => eligible P a && accepts P b

def guard (P : Problem) := P.unknowns.all (accepts P)

theorem accepted (p : accepts P a = true) : Accepted (CallFocus.target P) (fun _ => 0) a := by
  induction a with
  | atom => trivial
  | arr a b _ ih =>
    simp only [accepts,eligible,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at p
    refine ⟨?_,ih p.2⟩
    rcases p.1 with h | ⟨e,l⟩
    · exact .inl ((fourth_rank _).2 h)
    · exact .inr ⟨_,_,e,levels_low l⟩

theorem auto (p : guard P = true) : solve P (fun _ => 0) = true ↔ Solvable P :=
  solve_iff fun _ m => accepted (List.all_eq_true.mp p _ m)

def answer? (P : Problem) := if guard P then some (solve P (fun _ => 0)) else Cellular.answer? P

theorem verdict (p : answer? P = some b) : b = true ↔ Solvable P := by
  rw [answer?] at p
  split at p
  · next h => cases p; exact auto h
  · exact Cellular.verdict p

theorem retains (p : Cellular.answer? P = some b) : answer? P = some b := by
  rw [answer?]
  split
  · next h => exact congrArg some (Bool.eq_iff_iff.mpr ((auto h).trans (Cellular.verdict p).symm))
  · exact p

theorem total (p : guard P = true) :
    ∃ b, answer? P = some b ∧ (b = true ↔ Solvable P) :=
  ⟨_,by rw [answer?,ite_eq_left p],auto p⟩

end Matching.Profile
