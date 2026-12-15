import CompleteHeadDecision
import RelayExamples
import ChoiceSignals
import StirlingBoundTerms

namespace Matching.CompleteHead
open Matching.Examples Counting

theorem growing (n : Nat) :
    guard (Recall.instanceAt n) flat = true ∧
    n+1 ≤ budget (Recall.instanceAt n) (countFunctions flat) ∧
    answer? (Recall.instanceAt n) = some true := by
  have p : guard (Recall.instanceAt n) flat = true := rfl
  have h := (auto p).mpr (Recall.unbounded n).1
  exact ⟨p,(Recall.exact_live n _).mp h,by rw [answer?,ite_eq_left p,h]⟩

theorem reentry :
    guard Demand.Reentry.problem flat = true ∧
    answer? Demand.Reentry.problem = some true := by
  have p : guard Demand.Reentry.problem flat = true := rfl
  exact ⟨p,by rw [answer?,ite_eq_left p,(auto p).mpr Demand.Reentry.outside.1]⟩

abbrev J := H ⇒ A
abbrev U := J ⇒ A

def box (s : Tm Γ A) : Tm Γ J :=
  .lam (.app (.var .vz) (.lam (.app (.var .vz) (ren shift (ren shift s)))))

def boxBody : Tm [A,D,U] A :=
  .app (.var (.vs (.vs .vz))) (box (.app (.var (.vs .vz))
    (.app (.var (.vs (.vs .vz))) (box (.var .vz)))))

def doubleCall : Tm [U] (D ⇒ D) := .lam (.lam boxBody)
def once : Tm [] (D ⇒ D) := .lam (.lam (.app (.var (.vs .vz)) (.var .vz)))
def twice : Tm [] (D ⇒ D) :=
  .lam (.lam (.app (.var (.vs .vz)) (.app (.var (.vs .vz)) (.var .vz))))

def boxYes : Problem := ⟨[U],D ⇒ D,doubleCall,once⟩
def boxNo : Problem := ⟨[U],D ⇒ D,doubleCall,twice⟩
def unbox : Tm [] U := .lam (.app (.var .vz) (.lam (.app (.var .vz) (.lam (.var .vz)))))

theorem box_possible : Solvable boxYes := ⟨push unbox empty,conv_iff.mpr rfl⟩

theorem box_impossible : ¬ Solvable boxNo := by
  rintro ⟨σ,h⟩
  let e : Assignment Cellular.Bits [] := fun x => nomatch x
  have eq := h.semantic Cellular.off e
  change eval Cellular.off e (sub σ doubleCall) = eval Cellular.off e twice at eq
  erw [eval_sub] at eq
  let fn (x : Bool) : Bool := eval Cellular.off e (σ .vz) (fun h => h (fun g => g x))
  have law (f : Bool → Bool) (x : Bool) : fn (f (fn x)) = f (f x) :=
    congrFun (congrFun eq f) x
  have id' (x : Bool) : fn x = x := law (fun _ => x) false
  have no := law (!·) false
  rw [id',id'] at no
  cases no

theorem nested :
    U.order = 6 ∧ Relay.guard boxYes = false ∧ Relay.guard boxNo = false ∧
    guard boxYes flat = true ∧ guard boxNo flat = true ∧
    answer? boxYes = some true ∧ answer? boxNo = some false := by
  have y : guard boxYes flat = true := rfl
  have n : guard boxNo flat = true := rfl
  refine ⟨rfl,rfl,rfl,y,n,?_,?_⟩
  · rw [answer?,ite_eq_left y,(auto y).mpr box_possible]
  · rw [answer?,ite_eq_left n,Bool.eq_false_iff.mpr (fun e => box_impossible ((auto n).mp e))]

abbrev Two := Choice.Duo ⇒ A
def incompatible : Problem :=
  ⟨[Two],A,
   .app (.app (.con 5 : Tm [Two] Binary) (.app (.var .vz) Choice.leftDuo))
     (.app (.var .vz) Choice.rightDuo),
   .app (.app (.con 5 : Tm [] Binary) (.con 0)) (.con 0)⟩

theorem rejected :
    Two.order = 5 ∧ feasible (countFunctions flat) Two = true ∧
    compatible incompatible = false ∧ Solvable incompatible :=
  ⟨rfl,rfl,rfl,push (.lam (.con 0)) empty,conv_iff.mpr rfl⟩

def firstCall : Tm Γ Choice.Duo :=
  .lam (.lam (.app (.var (.vs .vz)) (.lam (.con 1))))

def secondCall : Tm Γ Choice.Duo :=
  .lam (.lam (.app (.var (.vs .vz)) (.lam (.var .vz))))

def wildcard : Problem :=
  ⟨[Two],A,
   .app (.app (.con 5 : Tm [Two] Binary) (.app (.var .vz) firstCall))
     (.app (.var .vz) secondCall),
   .app (.app (.con 5 : Tm [] Binary) (.con 1)) (.con 0)⟩

theorem wildcard_yes :
    image (Γ := []) (fun _ => .rigid) exclude firstCall ≠
      image (Γ := []) (fun _ => .rigid) exclude secondCall ∧
    guard wildcard flat = true ∧ answer? wildcard = some true := by
  have p : guard wildcard flat = true := rfl
  have s : Solvable wildcard :=
    ⟨push (.lam (.app (.app (.var .vz) (.lam (.app (.var .vz) (.con 0)))) (.lam (.con 0)))) empty,
      conv_iff.mpr rfl⟩
  refine ⟨?_,p,by rw [answer?,ite_eq_left p,(auto p).mpr s]⟩
  intro h
  cases h

theorem audit_types :
    feasible (countFunctions flat) (StirlingBound.X StirlingBound.Z) = false ∧
    feasible (countFunctions flat) (StirlingBound.X StirlingBound.U) = false := ⟨rfl,rfl⟩

end Matching.CompleteHead
