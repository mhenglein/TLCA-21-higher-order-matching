import FixedDecide

/-! Put two tests at disjoint positions in a fixed forest. The
rest of each left side repeats the fixed constructors. -/
namespace Matching.Fixed.Forest

open Scan (O D P One)
open Adversary.Trim (C one)
open HOM.PCP (Input Solution)
variable {Γ Δ : Ctx} {S T : Ty}

inductive Pattern where
  | leaf
  | unary (t : Pattern)
  | pair (s t : Pattern)
  | zero
  | step
  | fork

def out : Pattern → Goal
  | .leaf => .a
  | .unary t => .c (out t)
  | .pair l r => .p (out l) (out r)
  | .zero => .a
  | .step => .c .a
  | .fork => .p .a .a

def build (q : Tm Γ C) : Pattern → Tm Γ O
  | .leaf => base
  | .unary t => .app succ (build q t)
  | .pair l r => Scan.pair (build q l) (build q r)
  | .zero => first q
  | .step => second q succ
  | .fork => second q branch

def Need (z : Bool) : Pattern → Prop
  | .leaf => False
  | .unary t => Need z t
  | .pair l r => Need z l ∨ Need z r
  | .zero => z = false
  | .step | .fork => z = true

def Holds (q : Tm [] C) (w : Pattern) := Conv (build q w) (ground (out w))

def Evidence (q : Tm [] C) : Bool → Prop
  | false => Conv (first q) base
  | true => Conv (second q succ) (.app succ base) ∨ Conv (second q branch) (.app branch base)

theorem all_one (q : Tm [] C) (h : Conv q one) (w : Pattern) : Holds q w := by
  induction w with
  | leaf => exact .refl _
  | unary _ ih => exact .app (.refl _) ih
  | pair _ _ l r => exact Scan.pair_iff.mpr ⟨l,r⟩
  | zero => exact ((ground_test q succ rfl).mpr h).1
  | step => exact ((ground_test q succ rfl).mpr h).2
  | fork => exact ((ground_test q branch rfl).mpr h).2

theorem evidence (q : Tm [] C) (w : Pattern) (h : Holds q w) (z : Bool) (k : Need z w) :
    Evidence q z := by
  induction w with
  | leaf => exact False.elim k
  | unary _ ih => exact ih (unary_inv h) k
  | pair _ _ l r =>
    obtain ⟨a,b⟩ := Scan.pair_iff.mp h
    exact Or.elim k (l a) (r b)
  | zero =>
    change z = false at k
    subst z
    exact h
  | step =>
    change z = true at k
    subst z
    exact Or.inl h
  | fork =>
    change z = true at k
    subst z
    exact Or.inr h

theorem tested (q : Tm [] C) (h : ∀ z, Evidence q z) : Conv q one := by
  rcases h true with a|b
  · exact (ground_test q succ rfl).mp ⟨h false,a⟩
  · exact (ground_test q branch rfl).mp ⟨h false,b⟩

theorem substitute (q : Tm Γ C) (σ : Sub Γ Δ) (w : Pattern) :
    sub σ (build q w) = build (sub σ q) w := by
  induction w with
  | unary _ ih => rw [build,sub,ih]; rfl
  | pair _ _ l r => rw [build,Scan.pair,sub,sub,l,r]; rfl
  | leaf | zero | step | fork => rfl

end Matching.Fixed.Forest
