import LoftBelow

namespace Matching.Loft

open Exposure (normal correct)
open SelectorUse (hold)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k : Nat}

variable {t u x y : Tm Γ a}

theorem Below.read (p : Below d a t u) : Clear d t → Conv t u := (forms d a).1 p

theorem Below.var (d : Nat) (x : Var Γ a) : Below d a (.var x) (.var x) :=
  (forms d a).2 ⟨_,.refl _,.var _,fun _ => .refl _⟩

theorem Below.con (d : Nat) (Γ : Ctx) (a : Ty) (j : Nat) :
    Below d a (Γ := Γ) (.con j) (.con j) :=
  (forms d a).2 ⟨_,.refl _,.con _,fun _ => .refl _⟩

theorem Below.lam {x y : Tm (a :: Γ) b}
    (h : ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (u v : Tm Δ a), Below d a u v →
      Below d b (sub (single u) (ren (rlift ρ) x)) (sub (single v) (ren (rlift ρ) y))) :
    Below d (a ⇒ b) (.lam x) (.lam y) :=
  fun ρ u v r => (h ρ u v r).conv (Conv.beta _ _).symm (Conv.beta _ _).symm

theorem Below.term (t : Tm Γ a) (e f : Sub Γ Δ) (p : ∀ {b} (x : Var Γ b), Below d b (e x) (f x)) :
    Below d a (sub e t) (sub f t) := by
  induction t generalizing Δ with
  | var j => exact p j
  | con j => exact .con _ _ _ _
  | app _ _ l h => exact Below.app (l e f p) (h e f p)
  | lam x ih =>
    apply Below.lam
    intro Ξ ρ v w h
    rw [under_lam,under_lam]
    apply ih
    intro b j
    cases j with
    | vz => exact h
    | vs j => exact (p j).rename ρ

theorem Below.self (d : Nat) (t : Tm Γ a) : Below d a t t := by
  have s := term (d := d) t vars vars (fun z => var d z)
  rwa [sub_id] at s

theorem Below.blank (d : Nat) (u : Tm Γ a) : Below d a (Loft.blank d Γ a) u := by
  induction a generalizing Γ with
  | atom i => exact fun h => False.elim (shaded d Γ (.atom i) h)
  | arr a b _ ih =>
    intro Δ ρ v w _
    rw [blank_ren,Loft.blank]
    refine (ih (.app (ren ρ u) w)).conv ?_ (.refl _)
    refine Conv.symm ((Conv.beta _ _).trans ?_)
    rw [blank_sub]
    exact .refl _

theorem Below.trans (p : Below d a t u) (q : Below d a u x) : Below d a t x := by
  induction a generalizing Γ with
  | atom => exact fun z => (p z).trans (q (z.conv (p z)))
  | arr _ _ _ ih =>
    intro Δ ρ s t e
    exact ih (p ρ s s (.self _ _)) (q ρ s t e)

end Matching.Loft
