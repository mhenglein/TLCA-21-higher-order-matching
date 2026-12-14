import AdvComputeLoop

/-! Iteration with a counter. A computation of the step need only
work at the actual indices of the finite traversal. -/
namespace Matching.Adversary.Run

open Source
variable {I J X Y : Type}
open Tree
variable {s f g h : I → Tree} {t : J → Tree} {p q : Prog} {x y z : Tree}
variable {n m : I → Nat} {b : I → Bool}

def num : Nat → Tree
  | 0 => nil
  | n+1 => .node nil (num n)

abbrev Num (s : I → Tree) (f : I → Nat) := Builds s (fun i => num (f i))

theorem Num.fixed (s : I → Tree) (n : Nat) : Num s (fun _ => n) := Builds.const _ _

theorem Num.succ (h : Num s n) : Num s (fun i => n i + 1) :=
  (Builds.const s nil).node h

theorem Num.positive (h : Num s n) : Bit s (fun i => decide (0 < n i)) := by
  refine h.nonempty.congr ?_
  intro i
  change truth (nonempty (num (n i))) = truth (decide (0 < n i))
  cases n i <;> rfl

theorem Builds.iter (n : I → Nat) (v : I → Nat → Tree)
    (first : Builds s (fun i => v i 0))
    (cond : Bit (fun j : I × Nat => v j.1 j.2) (fun j => decide (j.2 < n j.1)))
    (step : Builds (fun j : Σ i, Fin (n i) => v j.1 j.2.val)
      (fun j => v j.1 (j.2.val+1))) :
    Builds s (fun i => v i (n i)) := by
  refine Builds.loopOn (fun j : I × Nat => v j.1 j.2) (fun j => (j.1,j.2+1))
    (fun j => decide (j.2 < n j.1)) (fun i => (i,0)) (fun i => (i,n i)) first cond ?_ ?_
    (fun _ => by simp)
  · exact step.restrict (fun j : {z : I × Nat // decide (z.2 < n z.1) = true} => ⟨j.val.1,j.val.2,of_decide_eq_true j.property⟩)
  · intro i
    have go : ∀ k r : Nat, k+r = n i → Path
        (fun a b : I × Nat => decide (a.2 < n a.1) = true ∧ b = (a.1,a.2+1)) (i,k) (i,n i) := by
      intro k r
      induction r generalizing k with
      | zero =>
        intro e
        have h : k = n i := e
        rw [h]
        exact .stop
      | succ r ih =>
        intro e
        exact .next ⟨decide_eq_true (show k < n i by omega),rfl⟩ (ih (k+1) (by omega))
    exact go 0 _ (Nat.zero_add _)

def recEnv (s : I → Tree) (n : I → Nat) (u : I → Nat → Tree)
    (j : Σ i, Fin (n i)) : Tree :=
  .node (s j.1) (.node (num j.2.val) (u j.1 j.2.val))

def counterState (s : I → Tree) (n : I → Nat) (u : I → Nat → Tree) (i : I) (k : Nat) :=
  Tree.node (num (n i - k)) (.node (s i) (.node (num k) (u i k)))

theorem Num.recur (a : Num s n) (u : I → Nat → Tree)
    (base : Builds s (fun i => u i 0))
    (step : Builds (recEnv s n u) (fun j => u j.1 (j.2.val+1))) :
    Builds s (fun i => u i (n i)) := by
  have result : Builds s (fun i => counterState s n u i (n i)) := by
    apply Builds.iter n (counterState s n u)
    · exact a.node ((Builds.input _).node ((Num.fixed _ 0).node base))
    · let v : I × Nat → Tree := fun j => counterState s n u j.1 j.2
      have k : Num v (fun j => n j.1 - j.2) := (Builds.input v).left
      exact k.positive.congr fun j => by simp [show 0 < n j.1 - j.2 ↔ j.2 < n j.1 by omega]
    · let v : (Σ i, Fin (n i)) → Tree := fun j => counterState s n u j.1 j.2.val
      have tail : Num v (fun j => n j.1 - (j.2.val + 1)) := by
        have e : Builds v (fun j => Tree.node nil (num (n j.1 - (j.2.val + 1)))) := by
          have d : Num v (fun j => n j.1 - j.2.val) := (Builds.input v).left
          refine d.congr ?_
          intro j
          change num (n j.1 - j.2.val) = _
          rw [show n j.1 - j.2.val = (n j.1 - (j.2.val + 1)) + 1 by omega,num]
        exact e.right
      have r : Builds v (recEnv s n u) := (Builds.input v).right
      have z : Num v (fun j => j.2.val) := r.right.left
      exact tail.node (r.left.node (z.succ.node (r.bind step)))
  exact result.right.right.right

end Matching.Adversary.Run
