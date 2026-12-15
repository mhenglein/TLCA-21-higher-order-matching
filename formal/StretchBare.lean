import StretchCheaper

namespace Matching.StretchOps

open Callback (Batch O Labels)
open Visibility (Family Envs Bare Reads safe_reads_bare bare_app bare_var bare_const safe_term)

def Full (a : Ty) (x : Family a) :=
  Reads a x ∧ (a.order ≤ 4 → Visibility.Safe a x)

def Partial (a : Ty) (h : Bool) (x : Family a) :=
  if h && !atom a then Bare a x else a.order ≤ 4 ∧ Visibility.Safe a x

def obs (e : Envs Γ) (X : Batch Γ a) : Family a := fun k => eval rigid (e k) (X k)

def Permit (B : Labels Γ) (R : Plan Γ) (e : Envs Γ) :=
  ∀ {a} (x : Var Γ a) (n : Nat), Partial a (hard B R (.var x))
    (obs e (fun k => choose k n (R x) x))

variable {Γ : Ctx} {a b : Ty} {e : Envs Γ} {B : Labels Γ} {R : Plan Γ}
  {n i : Nat} {q : Bool} {x : Family a} {t : Tm Γ a}

theorem full_of_safe (h : Visibility.Safe a x) : Full a x :=
  ⟨(safe_reads_bare _).1 _ h,fun _ => h⟩

theorem partial_bare (h : Bare a x) : Partial a true x := by
  cases a with
  | arr => exact h
  | atom => exact ⟨Nat.le_add_right 1 3,(safe_reads_bare _).2 _ h⟩

theorem Partial.whole {x : Family (O i)} (p : Partial (O i) q x) : Full (O i) x := by
  have h : (O i).order ≤ 4 ∧ Visibility.Safe (O i) x := by
    cases q <;> exact p
  exact full_of_safe h.2

theorem Partial.app {f : Batch Γ (a ⇒ b)} {v : Batch Γ a} (n : Nat)
    (h : Partial (a ⇒ b) q (obs e f)) (p : Full a (obs e v)) :
    Partial b q (obs e (fun k => finish k n q (.app (f k) (v k)))) := by
  cases q with
  | false =>
    have u : (a ⇒ b).order ≤ 4 ∧ Visibility.Safe (a ⇒ b) (obs e f) := h
    obtain ⟨s,g⟩ := Nat.max_le.mp u.1
    have m := u.2 _ (p.2 (Nat.le_trans (Nat.le_succ _) s))
    cases b with
    | arr => exact ⟨g,m⟩
    | atom =>
      simp only [finish,Bool.false_eq_true,and_false,ite_false]
      exact ⟨g,m⟩
  | true =>
    have w : Bare (a ⇒ b) (obs e f) := h
    have m := bare_app w p.1
    cases b with
    | arr => exact m
    | atom =>
      refine ⟨Nat.le_add_right 1 3,Visibility.cut_head n m ?_⟩
      intro k ne
      simp only [obs,finish,ne,false_and,ite_false]
      rfl

end Matching.StretchOps
