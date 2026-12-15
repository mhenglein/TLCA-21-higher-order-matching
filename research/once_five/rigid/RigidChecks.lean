import RigidSix
import SixChecks

/-! The input can use a constructor of order eight. Even a bound
variable of order six in a constructor argument is rigid. -/
namespace Matching.OnceSix.Rigid.Tests
open OnceFive (root count)
open OnceFive.Tests (O U C top)
open OnceSix.Tests (T A K R actual input)
abbrev P := T ⇒ O
abbrev D := P ⇒ O

/-- λ f x. c (λ r. r (actual f x)), where c has order eight. -/
def goal : Tm [] C :=
  .lam (.lam (.app (.con 23 : Tm _ D)
    (.lam (.app (.var .vz) (ren shift (actual true))))))

def high (live : Bool) : Problem := ⟨[T],C,input live,goal⟩

/-- λ h. c (λ r. r h). The supplied h is passed intact. -/
def answer : Tm [] T :=
  .lam (.app (.con 23 : Tm _ D) (.lam (.app (.var .vz) (.var (.vs .vz)))))

theorem hit : Solves (high true) (root answer) := conv_iff.mpr rfl

/-- c observes its function argument with the probe λh. h (λp q. p I). -/
def readC : Constants (fun _ => Nat) :=
  fun a _ => if e : a = D then e.symm ▸
    (show Val (fun _ => Nat) D from fun c => c (fun h => h (fun p _ => p id)))
  else OnceFive.Tests.zero a

theorem no_match : ¬ Solvable (high false) := by
  rintro ⟨σ,e⟩
  change Conv (sub σ (input false)) goal at e
  have h := e.semantic readC (fun i => nomatch i)
  erw [eval_sub (D := fun _ => Nat)] at h
  have p := congrFun (congrFun h (fun _ => (0 : Nat))) (0 : Nat)
  have q := congrFun (congrFun h (fun _ => (1 : Nat))) (0 : Nat)
  exact Nat.zero_ne_one (p.symm.trans q)

theorem promise (live : Bool) : Single (high live) ∧ count (code (high live).lhs) = 1 :=
  ⟨⟨⟨T,rfl,by decide⟩,(OnceSix.Tests.promised live).1.2.1⟩,(OnceSix.Tests.promised live).2⟩

theorem high_orders : T.order = 6 ∧ C.order = 3 ∧ D.order = 8 ∧
    top goal = 8 ∧ top answer = 8 ∧ top (input true) = 6 ∧
    symbols goal = [(D,23)] := by decide

theorem verdict : solve (high true) = true ∧ solve (high false) = false :=
  ⟨(solve_iff _ (promise true).1).mpr ⟨_,hit⟩,
    Bool.eq_false_iff.mpr (fun h => no_match ((solve_iff _ (promise false).1).mp h))⟩

/-- λ f x. c (λ r. r (λ k. Z (actual f x))).
The unique unknown now lies below the high-order constructor. -/
def below : Tm [T] C :=
  .lam (.lam (.app (.con 23 : Tm _ D)
    (.lam (.app (.var .vz)
      (.lam (.app (.var (.vs (.vs (.vs (.vs .vz)))))
        (ren shift (ren shift (actual true)))))))))

def under : Tm [] C :=
  .lam (.lam (.app (.con 23 : Tm _ D)
    (.lam (.app (.var .vz)
      (.lam (.app (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz)))))))))

theorem below_hits : count (code below) = 1 ∧ count (nf below) = 1 ∧
    top below = 8 ∧ top under = 8 ∧ solve ⟨[T],C,below,under⟩ = true := by
  refine ⟨rfl,rfl,rfl,rfl,(both_counts _ _ (by decide) rfl rfl).mpr ?_⟩
  exact ⟨root OnceSix.Tests.nested,conv_iff.mpr rfl⟩

end Matching.OnceSix.Rigid.Tests
