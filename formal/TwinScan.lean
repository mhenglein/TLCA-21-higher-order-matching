import TwinGroup
import CallbackProgram

/-! Both choices of distinguished child in the first-visit
program. The four auxiliary variables stand for all subsets of
the two positions. -/
namespace Matching.Twin

open Examples
open Counting (R)
open Choice (Duo Want ThroughGates)

abbrev G := Callback.G 0 2
abbrev Four := [G,G,G,G]

def panel : Callback.Panel Four 0 2 := fun s =>
  if 0 ∈ s then
    if 1 ∈ s then .vz else .vs .vz
  else
    if 1 ∈ s then .vs (.vs .vz) else .vs (.vs (.vs .vz))

def bank : Sub Four [Duo] :=
  push (Callback.selector .vz [0,1]) (push (Callback.selector .vz [0])
    (push (Callback.selector .vz [1]) (push (Callback.selector .vz []) empty)))

theorem implements (s : Callback.Word 2) :
    bank (panel s) = Callback.selector (Γ := [Duo]) .vz s := by
  unfold panel
  by_cases p : (0 : Fin 2) ∈ s <;> by_cases q : (1 : Fin 2) ∈ s <;>
    simp only [p,q,ite_true,ite_false] <;>
    simp [bank,push,Callback.selector,Callback.closeBlock,Callback.feed,
      Callback.offer,Callback.bound,Callback.raise,p,q] <;> rfl

def scan (j : Fin 2) : Tm [] Want := .lam (sub bank (Callback.program panel j))

def other : Tm [R,R] A :=
  .app (.var .vz) (.lam (.app (.var (.vs (.vs .vz)))
    (.lam (.app (.var (.vs (.vs .vz))) (.lam (.var .vz))))))

theorem children (x : Var [R,R] a) :
    Choice.Available a (Choice.old x) (Choice.new x) := by
  cases x with
  | vz => exact .arg
  | vs i =>
    cases i with
    | vz => exact .last
    | vs j => cases j

theorem scans (j : Fin 2) : ThroughGates (scan j) := by
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · exact ⟨_,Choice.old,Choice.new,Choice.forced,children,rfl,rfl⟩
  · exact ⟨_,Choice.old,Choice.new,other,children,rfl,rfl⟩

end Matching.Twin
