import FixedView

/-! Two ground tests, or a single unary-function test. The arguments
to each test may contain rigid symbols of arbitrary type. -/
namespace Matching.Fixed

open Scan (O D P N)
open Adversary.Trim (C one)
open Adversary.Powers (Counts Model black nil dark up observe recognize numeral)
variable {Γ Δ : Ctx} {S : Ty}

def base : Tm Γ O := .con 0
def succ : Tm Γ D := .con 1
def branch : Tm Γ D := .app (.con 2 : Tm Γ P) base
def skip : Tm Γ D := .lam (.var .vz)

def first (q : Tm Γ C) : Tm Γ O := .app (.app q skip) base
def second (q : Tm Γ C) (s : Tm Γ D) : Tm Γ O :=
  .app (.app q skip) (.app (.app q s) base)

def probe : Tm Γ (C ⇒ D) :=
  .lam (.lam (.app (.app (.var (.vs .vz)) skip)
    (.app (.app (.var (.vs .vz)) succ) (.var .vz))))

def single (q : Tm Γ C) : Tm Γ D := .app probe q

theorem ground_test (q : Tm [] C) (s : Tm [] D)
    (e : eval colors Scan.Empty s = Nat.succ) :
    Conv (first q) base ∧ Conv (second q s) (.app s base) ↔ Conv q one := by
  constructor
  · rintro ⟨a,b⟩
    have u : run q 0 0 = 0 := a.semantic colors Scan.Empty
    have v := b.semantic colors Scan.Empty
    change eval colors Scan.Empty q id
      (eval colors Scan.Empty q (eval colors Scan.Empty s) (0 : Nat)) =
        eval colors Scan.Empty s (0 : Nat) at v
    erw [e] at v
    change run q 0 (run q 1 0) = 1 at v
    obtain ⟨k,m,l,h,g⟩ := view q
    rw [h] at u
    rw [h,h] at v
    cases l with
    | false => simp at u v; omega
    | true =>
      simp at u v
      subst k
      have hm : m = 1 := by omega
      subst m
      exact g rfl rfl
  · intro h
    have k : Conv (.app q skip) skip :=
      (Conv.app h (.refl _)).trans (conv_iff.mpr rfl)
    have l : Conv (.app q s) s :=
      (Conv.app h (.refl _)).trans ((Conv.beta _ _).trans (Conv.eta s).symm)
    refine ⟨(Conv.app k (.refl _)).trans (conv_iff.mpr rfl),?_⟩
    exact (Conv.app k (Conv.app l (.refl base))).trans (Conv.beta _ _)

theorem unary_test (q : Tm [] C) : Conv (single q) succ ↔ Conv q one := by
  constructor
  · intro h
    have e : ∀ n : Nat, run q 0 (run q 1 n) = n + 1 :=
      fun n => congrFun (h.semantic colors Scan.Empty) n
    obtain ⟨k,m,l,h,g⟩ := view q
    have u := e 0
    have v := e 1
    simp only [h,Nat.mul_zero,Nat.mul_one] at u v
    cases l with
    | false => simp at u v; omega
    | true =>
      simp at u v
      have hm : m = 1 := by omega
      subst m
      exact g (by omega) rfl
  · intro h
    exact (Conv.app (Conv.refl probe) h).trans (conv_iff.mpr rfl)

theorem binary_test (q : Tm [] C) :
    Conv (Scan.pair (first q) (second q branch)) (Scan.pair base (.app branch base)) ↔
    Conv q one := Scan.pair_iff.trans (ground_test q branch rfl)

end Matching.Fixed
