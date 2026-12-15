import Rank

/-! Observe one ground computation of a fixed atom at a time.
    Function prefixes are compared structurally. The marker for a
    full term counts the leading lambdas still to cross before the
    computation at the distinguished atom can be observed. -/
namespace Matching.Focus

structure Watch where
  atom : Nat
  slot : Nat
  tag : Code

def mark (i : Nat) (a : Ty) : Option Nat :=
  if a.result = i then some a.arity else none

def step : Option Nat → Option Nat
  | some (j+1) => some j
  | _ => none

theorem advance (i : Nat) (a b : Ty) : step (mark i (a ⇒ b)) = mark i b := by
  simp only [mark,Ty.result,Ty.arity]
  by_cases h : b.result = i <;> simp only [h,ite_true,ite_false,step]

/-- A marked result may have arbitrary structure so long as no strict
    descendant reached by entering an argument ends in the same atom. -/
def clearBelow (i : Nat) : Code → Bool
  | .var _ | .con _ => true
  | .lam t => clearBelow i t
  | .app a f t => decide (a.result ≠ i) && (clearBelow i f && clearBelow i t)

def safeAt (i : Nat) : Option Nat → Code → Bool
  | some 0, t => clearBelow i t
  | _, .var _ | _, .con _ => true
  | q, .lam t => safeAt i (step q) t
  | _, .app a f t => safeAt i none f && safeAt i (mark i a) t

def Safe (i : Nat) (a : Ty) (t : Code) := safeAt i (mark i a) t = true

def Checks (w : Watch) (n : Nat) (x y : Code) :=
  n = w.slot → x = w.tag → y = w.tag

inductive Link (w : Watch) : Option Nat → Nat → Code → Code → Prop
  | var : Link w q n (.var i) (.var i)
  | con : Link w q n (.con i) (.con i)
  | lam : Link w (step q) (n+1) x y → Link w q n (.lam x) (.lam y)
  | app : Link w none n f g → Link w (mark w.atom a) n x y →
      Link w q n (.app a f x) (.app a g y)
  | watch : Checks w n x y → Link w (some 0) n x y

variable {w : Watch} {i n : Nat} {q : Option Nat} {x y : Code}

theorem unchanged (h : Link w none n x y) (c : clearBelow w.atom x = true) :
    x = y := by
  induction x generalizing n y with
  | var | con => cases h; rfl
  | lam _ ih =>
    cases h with
    | lam l => exact congrArg Code.lam (ih l c)
  | app a _ _ hf ht =>
    cases h with
    | app l r =>
      simp only [clearBelow,Bool.and_eq_true,decide_eq_true_eq] at c
      rw [mark,ite_eq_right c.1] at r
      exact congr (congrArg (Code.app a) (hf l c.2.1)) (ht r c.2.2)

theorem observed (h : Link w (some 0) n x y) (c : clearBelow w.atom x = true) :
    Checks w n x y := by
  cases h with
  | watch e => exact e
  | con | var => exact fun _ z => z
  | lam l =>
    intro _ z
    rw [← unchanged l c]
    exact z
  | app l r =>
    simp only [clearBelow,Bool.and_eq_true,decide_eq_true_eq] at c
    rw [mark,ite_eq_right c.1] at r
    intro _ z
    rw [← unchanged l c.2.1,← unchanged r c.2.2]
    exact z

theorem recover (s : safeAt i q x = true)
    (h : ∀ d t, clearBelow i t = true → Link ⟨i,d,t⟩ q n x y) : x = y := by
  induction x generalizing q n y with
  | var j | con j =>
    have u := h 0 (.con 0) rfl
    cases u with
    | watch =>
      exact ((observed (h n _ rfl) rfl) rfl rfl).symm
    | _ => rfl
  | lam x ih =>
    by_cases m : q = some 0
    · subst q
      exact ((observed (h n (.lam x) s) s) rfl rfl).symm
    have e : safeAt i (step q) x = true := by
      cases q with
      | none => exact s
      | some j => cases j with
        | zero => exact False.elim (m rfl)
        | succ => exact s
    cases h 0 (.con 0) rfl with
    | watch => exact False.elim (m rfl)
    | lam l =>
      apply congrArg Code.lam
      apply ih (n := n+1) e
      intro d t z
      cases h d t z with
      | watch => exact False.elim (m rfl)
      | lam r => exact r
  | app a f x hf hx =>
    by_cases m : q = some 0
    · subst q
      exact ((observed (h n (.app a f x) s) s) rfl rfl).symm
    have e : safeAt i none f = true ∧ safeAt i (mark i a) x = true := by
      apply (Bool.and_eq_true _ _).mp
      cases q with
      | none => exact s
      | some j => cases j with
        | zero => exact False.elim (m rfl)
        | succ => exact s
    cases h 0 (.con 0) rfl with
    | watch => exact False.elim (m rfl)
    | app l r =>
      refine congr (congrArg (Code.app a) (hf (n := n) e.1 ?_)) (hx (n := n) e.2 ?_)
      · intro d t z
        cases h d t z with
        | watch => exact False.elim (m rfl)
        | app p _ => exact p
      · intro d t z
        cases h d t z with
        | watch => exact False.elim (m rfl)
        | app _ p => exact p

end Matching.Focus
