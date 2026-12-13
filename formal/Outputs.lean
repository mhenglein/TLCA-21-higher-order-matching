import Watch

/-! A proposed closed ground answer can be read at different binder
    depths. Require the same answer at every result of the chosen atom. -/
namespace Matching.Focus

def matchesAt (i : Nat) (s : Spine) : Option Nat → Nat → Code → Bool
  | some 0, d, t => clearBelow i t && decide (s d = t)
  | _, _, .var _ | _, _, .con _ => true
  | q, d, .lam t => matchesAt i s (step q) (d+1) t
  | _, d, .app a f t => matchesAt i s none d f && matchesAt i s (mark i a) d t

variable {s : Spine} {i n : Nat} {q : Option Nat} {x y : Code}

/-- Use one comparison at the root for unmarked structure, plus
    one at each depth where the chosen tag is admissible. -/
def Family (i : Nat) (s : Spine) (q : Option Nat) (n : Nat) (x y : Code) :=
  ∀ d, clearBelow i (s d) = true → Link ⟨i,d,s d⟩ q n x y

theorem found (h : Family i s (some 0) n x y) (f : matchesAt i s (some 0) n x = true) :
    x = y := by
  rw [matchesAt,Bool.and_eq_true,decide_eq_true_eq] at f
  have z : clearBelow i (s n) = true := f.2.symm ▸ f.1
  exact f.2.symm.trans ((observed (h n z) f.1) rfl f.2.symm).symm

theorem read_family (z : clearBelow i (s 0) = true) (h : Family i s q n x y)
    (f : matchesAt i s q n x = true) : x = y := by
  induction x generalizing q n y with
  | var | con =>
    cases h 0 z with
    | watch => exact found h f
    | _ => rfl
  | lam t ih =>
    by_cases e : q = some 0
    · subst q; exact found h f
    have g : matchesAt i s (step q) (n+1) t = true := by
      cases q with
      | none => exact f
      | some j => cases j with
        | zero => exact False.elim (e rfl)
        | succ => exact f
    cases h 0 z with
    | watch => exact False.elim (e rfl)
    | lam l =>
      apply congrArg Code.lam
      refine ih ?_ g
      intro d o
      cases h d o with
      | watch => exact False.elim (e rfl)
      | lam r => exact r
  | app a u v ih ik =>
    by_cases e : q = some 0
    · subst q; exact found h f
    have g : matchesAt i s none n u = true ∧ matchesAt i s (mark i a) n v = true := by
      apply (Bool.and_eq_true _ _).mp
      cases q with
      | none => exact f
      | some j => cases j with
        | zero => exact False.elim (e rfl)
        | succ => exact f
    cases h 0 z with
    | watch => exact False.elim (e rfl)
    | app l r =>
      refine congr (congrArg (Code.app a) (ih ?_ g.1)) (ik ?_ g.2)
      · intro d o
        cases h d o with
        | watch => exact False.elim (e rfl)
        | app p _ => exact p
      · intro d o
        cases h d o with
        | watch => exact False.elim (e rfl)
        | app _ p => exact p

end Matching.Focus
