import AdvCounter
import QFWord

/-! # Church multiplication in a model with a numerical error value

All ground constants return 3, so the observations 1 and 2 are exact.
The right fold starting with two can never return one. It returns
two precisely when every factor returns one.
-/

namespace Matching.Adversary.Five

abbrev Gnd := Ty.atom 0
abbrev Un := Gnd ⇒ Gnd
abbrev Bi := Gnd ⇒ Gnd ⇒ Gnd
abbrev Ch := Un ⇒ Un
abbrev Nats (_ : Nat) := Nat
abbrev Value := Val Nats

def lost : (a : Ty) → Value a
  | .atom _ => (3 : Nat)
  | .arr _ b => fun _ => lost b

def failAt : Constants Nats := fun a _ => lost a
def blank : Assignment Nats [] := fun x => nomatch x

def score {Γ : Ctx} (e : Assignment Nats Γ) (t : Tm Γ Ch) : Nat :=
  eval failAt e t Nat.succ (0 : Nat)

variable {Γ : Ctx} {a : Ty} {A : Type}

def counterLink (R : Option Nat → A → Prop) :
    (a : Ty) → Powers.Model a → Val (fun _ => A) a → Prop
  | .atom _, x, y => R x y
  | .arr a b, f, g =>
    ∀ x y, counterLink R a x y → counterLink R b (f x) (g y)

theorem link_term {R : Option Nat → A → Prop} {k : Constants (fun _ => A)}
    (hk : ∀ a i, counterLink R a (Powers.black a) (k a i))
    (t : Tm Γ a) (e : Assignment Powers.Counts Γ) (g : Assignment (fun _ => A) Γ)
    (h : ∀ {b} (j : Var Γ b), counterLink R b (e j) (g j)) :
    counterLink R a (eval Powers.dark e t) (eval k g t) := by
  induction t with
  | var j => exact h j
  | con i => exact hk _ i
  | app _ _ ih l => exact ih e g h _ _ (l e g h)
  | lam _ ih =>
    intro u v p
    apply ih (extend u e) (extend v g)
    intro _ j
    cases j with
    | vz => exact p
    | vs i => exact h i

def protects (P : A → Prop) (x : Option Nat) (y : A) := x = none → P y

theorem failure {k : Constants (fun _ => A)} (P : A → Prop)
    (hk : ∀ a i, counterLink (protects P) a (Powers.black a) (k a i))
    (t : Tm [] Ch) (h : Powers.observe t = none) (f : A → A) (x : A)
    (step : ∀ y, P y → P (f y)) (g : Assignment (fun _ => A) []) :
    P (eval k g t f x) := by
  have good : counterLink (protects P) Un Powers.up f := by
    intro i y hi e
    cases i with
    | none => exact step y (hi rfl)
    | some => cases e
  exact link_term hk t Powers.nil g (fun j => nomatch j) _ _ good (some 0) x
    (fun e => nomatch e) h

theorem power_times (f : U A) (n : Nat) : Powers.power f n = times f n := by
  induction n with
  | zero => rfl
  | succ n ih => funext x; rw [Powers.power,times,ih]

theorem score_numeral (e : Assignment Nats Γ) (n : Nat) :
    score e (Powers.numeral n) = n := by
  unfold score
  erw [Powers.eval_numeral,power_times,times_succ,Nat.zero_add]

theorem score_low {t : Tm [] Ch} {n : Nat} (low : n < 3) :
    score blank t = n ↔ Conv t (Powers.numeral n) := by
  constructor
  · intro h
    cases e : Powers.observe t with
    | some j =>
      have conv := Powers.recognize.mp e
      have eq : j = n := by
        unfold score at h
        erw [conv.semantic failAt] at h
        exact (score_numeral blank j).symm.trans h
      exact eq ▸ conv
    | none =>
      have link : ∀ a i, counterLink (protects (fun y : Nat => 3 ≤ y)) a
          (Powers.black a) (failAt a i) := by
        intro a i
        induction a with
        | atom => exact fun _ => Nat.le_refl _
        | arr _ _ _ ih => exact fun _ _ _ => ih
      have bound : 3 ≤ score blank t :=
        failure _ link t e Nat.succ 0 (fun _ hy => Nat.le.step hy) blank
      omega
  · intro h
    unfold score
    rw [h.semantic failAt]
    exact score_numeral blank n

theorem missing (t : Tm [] Ch) (h : Powers.observe t = none)
    (f : Option Nat → Option Nat) (x : Option Nat) (step : f none = none) :
    eval Powers.dark Powers.nil t f x = none := by
  have link : ∀ a i, counterLink (protects (fun y : Option Nat => y = none)) a
      (Powers.black a) (Powers.dark a i) := by
    intro a i
    induction a with
    | atom => exact fun _ => rfl
    | arr _ _ _ ih => exact fun _ _ _ => ih
  exact failure _ link t h f x (fun y hy => hy ▸ step) Powers.nil

theorem numeral_eval {D : Nat → Type} {k : Constants D} (e : Assignment D Γ) (n : Nat)
    (f : U (D 0)) :
    eval k e (Powers.numeral n) f = times f n := by
  funext x
  erw [Powers.eval_numeral,power_times]

theorem preserves_missing (t : Tm [] Ch) :
    eval Powers.dark Powers.nil t Powers.up (none : Option Nat) = none := by
  cases e : Powers.observe t with
  | none => exact missing t e Powers.up none rfl
  | some n =>
    erw [(Powers.recognize.mp e).semantic Powers.dark,numeral_eval]
    clear e
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg Powers.up ih

theorem join_eval (s t : Tm Γ Ch) {D : Nat → Type} (k : Constants D) (e : Assignment D Γ)
    (f : U (D 0)) :
    eval k e (Powers.join s t) f = eval k e s (eval k e t f) := rfl

theorem join_numerals (n m : Nat) :
    Conv (Γ := []) (Powers.join (Powers.numeral n) (Powers.numeral m))
      (Powers.numeral (m * n)) := by
  apply by_eval
  intro e
  funext f
  erw [join_eval,numeral_eval,numeral_eval,numeral_eval,times_mul]

theorem join_factors {s t : Tm [] Ch} {n : Nat} (pos : 0 < n)
    (h : Powers.observe (Powers.join s t) = some n) :
    ∃ a b, Powers.observe s = some a ∧ Powers.observe t = some b ∧ b * a = n := by
  unfold Powers.observe at h
  erw [join_eval] at h
  cases l : Powers.observe s with
  | none =>
    erw [missing s l _ _ (preserves_missing t)] at h
    cases h
  | some a =>
    erw [(Powers.recognize.mp l).semantic Powers.dark,numeral_eval] at h
    cases r : Powers.observe t with
    | none =>
      cases a with
      | zero =>
        change some 0 = some n at h
        cases h
        cases pos
      | succ a =>
        have err := missing t r Powers.up
          (times (eval Powers.dark Powers.nil t Powers.up) a (some 0)) rfl
        have wrong : (none : Option Nat) = some n := err.symm.trans h
        cases wrong
    | some b =>
      refine ⟨a,b,rfl,rfl,?_⟩
      erw [(Powers.recognize.mp r).semantic Powers.dark,numeral_eval,times_mul] at h
      have e := Powers.numeral_read (b*a)
      unfold Powers.observe at e
      erw [numeral_eval] at e
      exact Option.some.inj (e.symm.trans h)

def combine : List (Tm Γ Ch) → Tm Γ Ch
  | [] => Powers.numeral 2
  | s :: ss => Powers.join s (combine ss)

theorem combine_sub (σ : Sub Γ []) (ss : List (Tm Γ Ch)) :
    sub σ (combine ss) = combine (ss.map (sub σ)) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change Powers.join (sub σ s) (sub σ (combine ss)) =
      Powers.join (sub σ s) (combine (ss.map (sub σ)))
    erw [ih]

theorem combine_ne_one (l : List (Tm [] Ch)) : Powers.observe (combine l) ≠ some 1 := by
  induction l with
  | nil => decide
  | cons t l ih =>
    intro h
    obtain ⟨a,b,_,v,e⟩ := join_factors (s := t) (t := combine l) (by decide : 0 < 1) h
    exact ih ((Nat.eq_one_of_mul_eq_one_right e) ▸ v)

theorem combine_two (l : List (Tm [] Ch)) :
    Conv (combine l) (Powers.numeral 2) ↔ ∀ t ∈ l, score blank t = 1 := by
  induction l with
  | nil => exact ⟨(fun _ _ h => nomatch h),fun _ => .refl _⟩
  | cons t l ih =>
    rw [List.forall_mem_cons,← ih,combine,score_low (by decide : 1 < 3)]
    constructor
    · intro h
      obtain ⟨a,b,u,v,e⟩ := join_factors (by decide : 0 < 2) (Powers.recognize.mpr h)
      have ne : b ≠ 1 := by intro eq; exact combine_ne_one l (eq ▸ v)
      have ha : a = 1 := by
        cases a with
        | zero => simp at e
        | succ a =>
          rw [Nat.mul_succ] at e
          cases b with
          | zero => simp at e
          | succ b => rw [Nat.succ_mul] at e; omega
      subst a
      rw [Nat.mul_one] at e
      exact ⟨Powers.recognize.mp u,Powers.recognize.mp (e ▸ v)⟩
    · rintro ⟨s,v⟩
      exact .trans (.app (.app (.refl Powers.mult) s) v) (join_numerals 1 2)

theorem equation_test (l : List (Tm Γ Ch)) (σ : Sub Γ []) :
    Conv (sub σ (combine l)) (Powers.numeral 2) ↔
      ∀ t ∈ l, score (fun i => eval failAt blank (σ i)) t = 1 := by
  rw [combine_sub,combine_two,List.forall_mem_map]
  simp only [score,eval_sub]

end Matching.Adversary.Five
