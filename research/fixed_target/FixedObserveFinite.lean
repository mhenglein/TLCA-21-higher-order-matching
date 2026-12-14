import FixedObserveZero

/-! More generally, an observer may assign an arbitrary label to each
numeral, provided the labels are eventually constant. Its last
exceptional positive value is enough to encode matching. -/
namespace Matching.Fixed.Observation

open Scan (N O D P)
open HOM.PCP (Input Solution)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty}
open Scan (One)
open Adversary.Powers (numeral)
open Adversary.Powers (power Counts dark up observe recognize eval_numeral)
open MachineDiagonal (Program)
variable {L : Type}

def Agree (a : Nat → L) (f g : Tm [] S) : Prop :=
  ∀ z : Tm [] (S ⇒ C), Uses [] z → a (count (.app z f)) = a (count (.app z g))

def ConstantAfter (a : Nat → L) (n : Nat) :=
  ∀ i j, n < i → n < j → a i = a j

theorem cutoff {n : Nat} {a : Nat → L} {f g : Tm [] S} (h : ConstantAfter a n)
    (e : Rel (cut n) S (value f) (value g)) : Agree a f g := by
  intro z _
  have p : count (.app z f) = count (.app z g) ∨
      (n < count (.app z f) ∧ n < count (.app z g)) :=
    relation_self (cut n) z f g e succ succ (relation_self _ succ)
      base base (relation_self _ base)
  exact p.elim (congrArg a) (fun v => h _ _ v.1 v.2)

theorem cutoff_reduction {n : Nat} {a : Nat → L} (u : 0 < n) (h : ConstantAfter a n)
    (gap : a n ≠ a (n+1)) (p : Input) :
    Solution p ↔ ¬ Agree a (termAt n false p) (termAt n true p) := by
  constructor
  · intro s e
    obtain ⟨z,v,l,r⟩ := contrast n p s
    have k := e z v
    rw [(matches_iff (.app z (termAt n false p)) ⟨v,typed _ _ _⟩ _).mp l,
        (matches_iff (.app z (termAt n true p)) ⟨v,typed _ _ _⟩ _).mp r] at k
    exact gap (k.trans (h _ _ (by omega) (by omega)))
  · intro t
    apply Classical.byContradiction
    intro b
    apply t
    apply cutoff h
    apply equal_query n u (Q p)
    intro x v
    exact b ((Fixed.reduction p).mpr ⟨push x empty,(is_one p _).mpr v⟩)

def Hard (a : Nat → L) :=
  ∀ d : Program, ¬ ∀ (S : Ty) (f g : Tm [] S), S.order = 6 → Uses [] f → Uses [] g →
    DecidesAt d (bits f g) (Agree a f g)

theorem hard {n : Nat} {a : Nat → L} (u : 0 < n) (h : ConstantAfter a n)
    (gap : a n ≠ a (n+1)) : Hard a :=
  fun d k => no_complement (pair_bits n) (cutoff_reduction u h gap) d
    (fun p => k _ _ _ (sixth p) (typed _ _ _) (typed _ _ _))

def easy [DecidableEq L] (a : Nat → L) (f g : Tm [] S) :=
  if a 0 = a 1 then true else agreeZero f g

theorem easy_iff [DecidableEq L] {a : Nat → L} (h : ConstantAfter a 0)
    {f g : Tm [] S} (p : Uses [] f) (q : Uses [] g) :
    easy a f g = true ↔ Agree a f g := by
  have k (i : Nat) : a i = if i = 0 then a 0 else a 1 := by
    split
    · next e => rw [e]
    · next e => exact h _ _ (by omega) (by decide)
  by_cases e : a 0 = a 1
  · simp only [easy,e,↓reduceIte,true_iff]
    intro z _
    rw [k (count (.app z f)),k (count (.app z g)),e]
    simp
  simp only [easy,e,↓reduceIte,zero p q]
  unfold EqAt Agree
  apply forall_congr'
  intro z
  apply forall_congr'
  intro v
  rw [matches_iff (.app z f) ⟨v,p⟩,matches_iff (.app z g) ⟨v,q⟩,
    k (count (.app z f)),k (count (.app z g))]
  by_cases l : count (.app z f) = 0 <;> by_cases r : count (.app z g) = 0 <;>
    simp [l,r,e,Ne.symm e]

theorem classify {a : Nat → L} {n : Nat} (h : ConstantAfter a n) :
    ConstantAfter a 0 ∨ Hard a := by
  induction n with
  | zero => exact .inl h
  | succ n ih =>
    by_cases e : a (n+1) = a (n+2)
    · apply ih
      intro i j l r
      have v (t : Nat) (p : n < t) : a t = a (n+2) := by
        by_cases u : t = n+1
        · exact u ▸ e
        · exact h t (n+2) (by omega) (by omega)
      exact (v _ l).trans (v _ r).symm
    · exact .inr (hard (by omega : 0 < n+1) h e)

end Matching.Fixed.Observation
