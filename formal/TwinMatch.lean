import TwinRel

namespace Matching.Twin

open Examples
open Counting (R)
open Choice (Duo Want)

def Gives (_ : Nat) (u : Note) (v : Spine) :=
  u.2 = true → applyW Choice.f Choice.g Choice.x u.1 = v

theorem ignore (a : Ty) (v : Obj a) : Link (M := Tree) Gives a (dim a) v := by
  induction a with
  | atom => exact fun h => nomatch h
  | arr _ _ _ ih => exact fun _ _ _ => ih _

theorem showLeft {u : Note} {v : Spine} (p : Gives 0 u v) :
    Gives 0 (pushL u) (Choice.f v) :=
  fun h => congrArg Choice.f (p h)

theorem showRight {u : Note} {v : Spine} (p : Gives 0 u v) :
    Gives 0 (pushR u) (Choice.g v) :=
  fun h => congrArg Choice.g (p h)

theorem old (t : Tm [] Want) :
    Gives 0 (report t true) (Choice.mean t Choice.Y Choice.k₁ Choice.l) := by
  have z := relate (C := rigid) (S := Gives) t (fun a _ => ignore a _) dark reflectVars
    (fun j => nomatch j)
  have r : Link (M := Tree) Gives Duo (signal true) Choice.Y :=
    fun _ _ k _ _ l => k _ _ (fun _ _ h => l _ _ (fun _ _ _ => h))
  have a : Link (M := Tree) Gives R (first true pushL goal) Choice.k₁ :=
    fun _ _ h => showLeft (h _ _ (fun _ => rfl))
  exact z _ _ r _ _ a _ _ (fun _ _ h => showRight (h _ _ (ignore A _)))

theorem new (t : Tm [] Want) :
    Gives 0 (report t false) (Choice.mean t Choice.Z Choice.k₂ Choice.l) := by
  have z := relate (C := rigid) (S := Gives) t (fun a _ => ignore a _) dark reflectVars
    (fun j => nomatch j)
  have r : Link (M := Tree) Gives Duo (signal false) Choice.Z :=
    fun _ _ k _ _ l => k _ _ (fun _ _ _ => l _ _ (fun _ _ _ => k _ _ (fun _ _ h => h)))
  have a : Link (M := Tree) Gives R (first false pushL goal) Choice.k₂ :=
    fun _ _ h => h _ _ (h _ _ (fun _ => rfl))
  exact z _ _ r _ _ a _ _ (fun _ _ h => showRight (h _ _ (ignore A _)))

def Exact (t : Tm [] Want) :=
  report t true = ([true,false],true) ∧ report t false = ([false],true)

theorem necessary {t : Tm [] Want} (p : Exact t) : ¬Choice.ThroughGates t := by
  have h := old t
  have k := new t
  rw [p.1] at h
  rw [p.2] at k
  apply Choice.necessary
  · apply conv_iff.mpr
    rw [Choice.open_call]
    exact congrFun (h rfl).symm 3
  · apply conv_iff.mpr
    rw [Choice.open_call]
    exact congrFun (k rfl).symm 3

end Matching.Twin
