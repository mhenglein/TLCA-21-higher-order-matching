import RepeatExamples

/-! Two different calls of one unknown at unbounded order. The two
    occurrences of the observed atom are on separate target branches. -/
namespace Matching.Focus.Branches
open Examples
open Demand (call single_guard fork arrow Valid costs size maximal)
abbrev Pair := A ⇒ A ⇒ B
abbrev Ask (b : Ty) := H b 0 ⇒ A

def send (b : Ty) (r : Nat) : Tm Γ (H b 0) := nested (.lam (.con r))
def once (b : Ty) (r : Nat) : Tm Γ (H b 0) := direct (.lam (.con r))

def join (x y : Tm Γ A) : Tm Γ B := .app (.app (.con 5 : Tm Γ Pair) x) y

def left (b : Ty) : Tm [Ask b] B :=
  join (.app (.var .vz) (send b 1)) (.app (.var .vz) (send b 2))

def plain (b : Ty) : Tm [Ask b] B :=
  join (.app (.var .vz) (once b 1)) (.app (.var .vz) (once b 2))

def target (r s : Nat) : Tm [] B := join (.con r) (.con s)
def task (b : Ty) (r s : Nat) := problem (left b) (target r s)

theorem leaf (b : Ty) (r : Nat) : (simplify 0 (send (Γ := Γ) b r)).out = once b r := by
  have eq : extract (b := b) (Γ := R b 0 :: Γ)
      (.app (.var (.vs .vz)) (.lam (.con r))) (i := 0) =
      some (.lam (.con r)) := by
    simp only [extract]
    rfl
  simp only [send,nested,simplify,ren,atApp,atLambda,dite_eq_left rfl,shift,eq,
    dite_eq_left trivial]
  erw [dite_eq_left (check_iff.mpr (.refl _))]
  rfl

theorem simplified (b : Ty) (r s : Nat) :
    pass 0 (task b r s) = problem (plain b) (target r s) := by
  have e := leaf (Γ := [Ask b]) b
  change problem ((simplify 0 (left b)).out) (target r s) = _
  have ne : D b 0 ≠ H b 0 := by
    intro h
    have t := congrArg Ty.order h
    simp only [Ty.order] at t
    omega
  have no (i : Nat) : atApp 0 (.var .vz : Tm [Ask b] (H b 0 ⇒ A)) (send b i) = none := by
    simp only [atApp,send,nested,ren,shift,atLambda,extract,dite_eq_right ne]
    rfl
  have out (i : Nat) : (simplify 0 (.app (.var .vz : Tm [Ask b] (H b 0 ⇒ A)) (send b i))).out =
      .app (.var .vz) (once b i) := by
    rw [simplify,no]
    exact congrArg (Tm.app (.var .vz)) (e i)
  change problem (join (simplify 0 (.app (.var .vz : Tm [Ask b] (H b 0 ⇒ A)) (send b 1))).out
    (simplify 0 (.app (.var .vz : Tm [Ask b] (H b 0 ⇒ A)) (send b 2))).out) _ = _
  rw [out,out]
  rfl

theorem payload (F : Frame) (b : Ty) (r : Nat) :
    Valid F (D b 0) (fun _ => F.interp A r) := by
  apply arrow.mpr
  intro x
  refine ⟨rfl,?_⟩
  intro p c h
  refine ⟨[],?_,?_,Nat.zero_le _,fun _ _ => h⟩ <;> intro _ m <;> cases m

theorem flat (F : Frame) (b : Ty) :
    Valid F (Ask b ⇒ B) (F.denote (.lam (plain b))) := by
  have h (r : Nat) : Valid F (H b 0) (F.denote (once (Γ := []) b r)) :=
    call (a := D b 0) (i := 0) _ (payload F b r)
  exact fork (F := F) (i := 0) (a := Ask b) 5 _ _
    (call (a := H b 0) _ (h 1)) (call (a := H b 0) _ (h 2))

end Matching.Focus.Branches
