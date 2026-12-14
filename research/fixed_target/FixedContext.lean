import FixedMachine

/-! Test only closed, definable arguments at arrow types. This is
essential for the converse with arbitrary nested uses of a query. -/
namespace Matching.Fixed

open Scan (N O D P)
open HOM.PCP (Input Solution)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty}

abbrev value (t : Tm [] S) := eval colors Scan.Empty t
abbrev nat (t : Tm [] O) : Nat := value t

structure Test where
  r : Nat → Nat → Prop
  refl : ∀ i, r i i
  trans : ∀ {i j k}, r i j → r j k → r i k
  succ : ∀ {i j}, r i j → r (i+1) (j+1)

def Rel (R : Test) : (a : Ty) → Val N a → Val N a → Prop
  | .atom _, x, y => R.r x y
  | a ⇒ b, f, g => ∀ x y : Tm [] a,
      Rel R a (value x) (value y) → Rel R b (f (value x)) (g (value y))

theorem zero_rel (R : Test) (a : Ty) : Rel R a (Scan.zero a) (Scan.zero a) := by
  induction a with
  | atom => exact R.refl 0
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem symbol_rel (R : Test) (t : Ty) (i : Nat) : Rel R t (colors t i) (colors t i) := by
  by_cases hp : t = P
  · subst t
    by_cases e : i = 2
    · subst i
      exact fun _ _ _ _ _ h => R.succ h
    · simp only [colors,dite_true,e,↓reduceIte]
      exact zero_rel R _
  · by_cases hc : t = D
    · subst t
      by_cases e : i = 1
      · subst i
        exact fun _ _ h => R.succ h
      · simp only [colors,hp,Scan.constants,dite_true,e,↓reduceIte]
        exact zero_rel R _
    · simp only [colors,hp,Scan.constants,hc]
      exact zero_rel R _

def assign (σ : Sub Γ []) : Assignment N Γ := fun i => value (σ i)

theorem assign_cons (σ : Sub Γ []) (x : Tm [] S) :
    @assign _ (push x σ) = @extend _ _ _ (value x) (assign σ) := by
  funext _ i
  cases i <;> rfl

theorem assigned (σ : Sub Γ []) (t : Tm Γ S) :
    value (sub σ t) = eval colors (assign σ) t := eval_sub colors t σ Scan.Empty

theorem related (R : Test) (t : Tm Γ S) (σ τ : Sub Γ [])
    (h : ∀ {b} (j : Var Γ b), Rel R b (value (σ j)) (value (τ j))) :
    Rel R S (eval colors (assign σ) t) (eval colors (assign τ) t) := by
  induction t with
  | var i => exact h i
  | con i => exact symbol_rel _ _ _
  | app f v l r =>
    have k := l σ τ h (sub σ v) (sub τ v)
    rw [assigned,assigned] at k
    exact k (r σ τ h)
  | lam t ih =>
    intro x y e
    have p := ih (push x σ) (push y τ) (by
      intro _ i
      cases i with
      | vz => exact e
      | vs i => exact h i)
    rw [assign_cons,assign_cons] at p
    exact p

theorem relation_self (R : Test) (t : Tm [] S) : Rel R S (value t) (value t) := by
  have p := related R t vars vars (fun i => nomatch i)
  rw [← assigned,sub_id] at p
  exact p

def Observes (R : Test) (f g : Tm [] S) :=
  ∀ z : Tm [] (S ⇒ O), R.r (nat (.app z f)) (nat (.app z g))

theorem context_lemma (R : Test) (f g : Tm [] (S ⇒ O))
    (h : ∀ x : Tm [] S, R.r (nat (.app f x)) (nat (.app g x))) :
    Observes R f g := by
  have r : Rel R (S ⇒ O) (value f) (value g) :=
    fun x y a => R.trans (relation_self R f x y a) (h y)
  exact fun z => relation_self R z f g r

theorem value_lam (t : Tm [S] T) (x : Tm [] S) :
    value (.app (.lam t) x) = value (sub (push x empty) t) := by
  rw [assigned,assign_cons]
  have k : @assign [] empty = @Scan.Empty := by funext _ i; cases i
  rw [k]
  rfl

end Matching.Fixed
