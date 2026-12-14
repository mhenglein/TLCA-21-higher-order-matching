import FixedContext

/-! Two equations of the literal form Z F = a and Z G = c a. The
argument terms F and G are closed. The new Z is free to use them
as often as it likes, including below other calls. -/
namespace Matching.Fixed

open Scan (N O D P)
open HOM.PCP (Input Solution)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty}
open Scan (One)
open Adversary.Powers (numeral)

def belowTwo : Test where
  r m n := n < 2 → m = n
  refl := fun _ _ => rfl
  trans := by
    intro x y z h k a
    rw [k a] at h
    exact h a
  succ := by
    intro x y h a
    exact congrArg Nat.succ (h (by omega))

theorem below_test (q : Tm [] C) (h : ¬ Conv q one) :
    belowTwo.r (nat (first q)) (nat (second q succ)) := by
  change run q 0 (run q 1 0) < 2 → run q 0 0 = run q 0 (run q 1 0)
  obtain ⟨k,m,l,e,w⟩ := view q
  simp only [e,Nat.mul_zero,Nat.mul_one]
  cases l with
  | false => simp
  | true =>
    simp
    intro a
    by_cases p : m = 1
    · subst m
      exact (h (w (by omega) rfl)).elim
    · omega

abbrev Ask (t : Ty) := t ⇒ O
abbrev Judge (t : Ty) := Ask t ⇒ O
def low (q : Tm [S] C) : Tm [] (Ask S) := .lam (first q)
def high (q : Tm [S] C) : Tm [] (Ask S) := .lam (second q succ)

theorem nested (q : Tm [S] C) (h : ∀ x : Tm [] S, ¬ Conv (sub (push x empty) q) one) :
    Observes belowTwo (low q) (high q) := by
  apply context_lemma
  intro x
  unfold nat low high
  rw [value_lam,value_lam]
  exact below_test _ (h x)

def call (f : Tm [] (Ask S)) : Tm [Judge S] O :=
  .app (.var .vz) (sub empty f)

def supply (x : Tm [] S) : Tm [] (Judge S) := .lam (.app (.var .vz) (sub empty x))

theorem weaken_close (σ : Sub Γ []) (t : Tm [] S) : sub σ (sub empty t) = t := by
  rw [sub_sub,empty_unique (fun i => sub σ (empty i)) vars,sub_id]

theorem supply_run (x : Tm [] S) (t : Tm [S] O) :
    Conv (.app (supply x) (.lam t)) (sub (push x empty) t) := by
  have a : Conv (.app (supply x) (.lam t)) (.app (.lam t) x) := by
    apply Conv.trans (Conv.beta _ _)
    change Conv (.app (.lam t) (sub (Matching.single (.lam t)) (sub empty x))) _
    rw [weaken_close]
    exact .refl _
  have b : @Matching.single [] S x = @push [] [] S x empty := by
    funext _ j
    cases j with
    | vz => rfl
    | vs i => cases i
  apply a.trans
  rw [← b]
  exact .beta _ _

theorem call_run (f : Tm [] (Ask S)) (σ : Sub [Judge S] []) :
    sub σ (call f) = .app (σ .vz) f := by
  rw [call,sub,weaken_close]
  rfl

def interpolate (q : Tm [S] C) : GroundPair :=
  ⟨Judge S,call (low q),call (high q),base,.app succ base⟩

theorem interpolate_takes (q : Tm [S] C) (x : Tm [] S)
    (h : Conv (sub (push x empty) q) one) :
    (interpolate q).Fits (push (supply x) empty) := by
  obtain ⟨l,r⟩ := (ground_test _ succ rfl).mpr h
  change Conv (sub _ (call (low q))) base ∧ Conv (sub _ (call (high q))) (.app succ base)
  rw [call_run,call_run]
  exact ⟨(supply_run x _).trans l,(supply_run x _).trans r⟩

theorem interpolate_gives (q : Tm [S] C) (h : (interpolate q).Solvable) :
    ∃ x : Tm [] S, Conv (sub (push x empty) q) one := by
  obtain ⟨σ,l,r⟩ := h
  change Conv (sub σ (call (low q))) base at l
  change Conv (sub σ (call (high q))) (.app succ base) at r
  erw [call_run] at l r
  apply Classical.byContradiction
  intro a
  have t := nested q (fun x v => a ⟨x,v⟩) (σ .vz)
  have i : nat (.app (σ .vz) (low q)) = 0 := l.semantic colors Scan.Empty
  have j : nat (.app (σ .vz) (high q)) = 1 := r.semantic colors Scan.Empty
  rw [i,j] at t
  exact Nat.zero_ne_one (t (by decide))

end Matching.Fixed
