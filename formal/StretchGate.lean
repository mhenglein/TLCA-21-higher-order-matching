import StretchCompare

namespace Matching.StretchOps

open Callback (O D K H G Iter Vec Block feed raise closeBlock)
open Visibility
open CompleteHead (altered)

variable {Γ : Ctx} {i r m n : Nat} {P : Test r}

def stretch (P : Test r) (b : Obj (G i r)) : Obj (G i r) :=
  mkG i (fun z => runG (i := i) b (fun _ => P z))

def expandCall (P : Test r) (v : Obj (Multi i r)) : Obj (Multi i r) :=
  fun b => v (stretch (i := i) P b)

theorem token (x : Mode → Tuple r) (j : Fin r) (p : Safe (O i) (fun k => x k j)) :
    Compare P n (O i) (fun k => x k j) (fun z => z j) (P (x (some n))) := by
  refine ⟨p,?_⟩
  intro e
  rw [← e]
  have eq : altered (a := O i) (fun k => x k j) n (x (some n) j) = (fun k => x k j) := by
    funext k
    by_cases h : k = some n
    · subst k; simp [altered];rfl
    · simp [altered,h];rfl
  rw [eq]
  exact p

theorem stretch_safe {f : Family (G i r)} {q : Tuple r → Obj (G i r)} {v : Obj (G i r)}
    (h : Compare P n (G i r) f q v) (e : (fun z => runG (i := i) (q z) z) = P) :
    Safe (G i r) (altered f n (stretch (i := i) P v)) := by
  apply safe_vector (a := O i) (b := O i)
  intro x p
  rw [altered_pour]
  have r := compare_vector (a := O i) (b := O i) h x id (fun _ => P (x (some n)))
    (fun j => token x j (p j))
  change Safe (O i) (altered _ n (runG (i := i) (stretch (i := i) P v) (x (some n))))
  exact (congrArg (fun w => Safe (O i) (altered
    (fun k => pour (a := O i) (b := O i) (f k) (x k)) n w))
    (run_mk i (fun z => runG (i := i) v (fun _ => P z)) (x (some n)))).mpr (r.2 e)

theorem compare_call (x : Family (Multi i r)) (p : Safe (Multi i r) x) :
    Compare P n (Multi i r) x (fun z b => runG (i := i) b z)
      (expandCall (i := i) P (x (some n))) := by
  refine ⟨p,?_⟩
  intro f q v h
  refine ⟨p _ h.safe,?_⟩
  intro e
  have g := p _ (stretch_safe h e)
  have eq : altered (a := O i) (fun k => x k (f k)) n
      (expandCall (i := i) P (x (some n)) v) =
      (fun k => x k (altered f n (stretch (i := i) P v) k)) := by
    funext k
    unfold altered
    split
    · next h => subst k; rfl
    · rfl
  rw [eq]
  exact g

end Matching.StretchOps
