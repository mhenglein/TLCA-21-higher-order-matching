import FixedZeroRows

/-! A separator returned by the leaf algorithm may use extra symbols
and types. Abstract its collapsed version over the step and the point
to obtain a pure tester with the same counts on all pure arguments. -/
namespace Matching.Fixed.Observation

open Scan (N O D P)
open HOM.PCP (Input Solution)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty}
open Scan (One)
open Adversary.Powers (numeral)
open Adversary.Powers (power Counts dark up observe recognize eval_numeral)
open Scan (GT mono forget recover Same)
open Adversary (Row HasBody decideLeaves leaves_iff)
variable {a : GT}

theorem mono_rep (h : One S) : ∃ a, S = mono a := by
  induction S with
  | atom i =>
    change i = 0 at h
    subst i
    exact ⟨.o,rfl⟩
  | arr a b l r =>
    obtain ⟨u,rfl⟩ := l h.1
    obtain ⟨v,rfl⟩ := r h.2
    exact ⟨.arr u v,rfl⟩

theorem pure_same (t : Tm Γ S) (p : Uses [] t) (e : Assignment N Γ) :
    eval colors e t = eval Scan.constants e t := by
  induction t with
  | var => rfl
  | con => cases p.2
  | app _ _ l r => rw [eval,eval,l p.1,r p.2]
  | lam _ ih => exact funext (fun _ => ih p.2 _)

def purify (k : Tm [] (mono a ⇒ O)) : Tm [] (mono a ⇒ C) :=
  .lam (.lam (.lam (.app (.app (.app
    (sub empty (witness (recover (a := .arr a .o) k))) (.var (.vs .vz)))
      (.var .vz)) (.var (.vs (.vs .vz))))))

theorem purify_uses (k : Tm [] (mono a ⇒ O)) : Uses [] (purify k) :=
  ⟨Scan.mono_one _,unary_ok,atom_ok,⟨⟨uses_weaken (witness_pure _),unary_ok⟩,atom_ok⟩,
    Scan.mono_one _⟩

theorem value_closed (t : Tm [] S) (e : Assignment N Γ) :
    eval colors e (sub empty t) = value t := by
  rw [eval_sub]
  have y : (fun {b} (j : Var [] b) => eval colors e (empty j)) = @Scan.Empty := by
    funext _ i
    cases i
  rw [y]

abbrev scanValue (t : Tm [] S) := eval Scan.constants Scan.Empty t

theorem purify_count (k : Tm [] (mono a ⇒ O)) (f : Tm [] (mono a)) (p : Uses [] f) :
    count (.app (purify k) f) = scanValue k (scanValue f) := by
  let v := recover (a := .arr a .o) k
  let e : Assignment N [O,D,mono a] := extend (D := N) (a := O) (0 : Nat)
    (extend (D := N) (a := D) Nat.succ (extend (a := mono a) (value f) Scan.Empty))
  have atF : Link (K := N) Eq a (value f)
      (GroundConversion.ev (recover f) GroundConversion.emptyEnv) := by
    rw [same_iff]
    simpa only [value,pure_same f p] using Scan.recovery f
  have tk := witness_link (K := N) Eq colors v Scan.Empty Nat.succ (0 : Nat)
    rfl (fun _ _ h => congrArg Nat.succ h)
  have left := tk _ _ atF
  have right := Scan.recovery (a := .arr a .o) k _ _ (Scan.recovery f)
  change eval colors e (sub empty (witness v)) Nat.succ (0 : Nat) (value f) =
    scanValue k (scanValue f)
  erw [value_closed]
  exact Eq.trans left (Eq.symm right)

theorem purify_all (h : One S) (k : Tm [] (S ⇒ O)) :
    ∃ z : Tm [] (S ⇒ C), Uses [] z ∧
      ∀ f : Tm [] S, Uses [] f → count (.app z f) = scanValue k (scanValue f) := by
  obtain ⟨a,rfl⟩ := mono_rep h
  exact ⟨purify k,purify_uses _,purify_count k⟩

end Matching.Fixed.Observation
