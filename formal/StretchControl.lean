import StretchCompatible

namespace Matching.StretchOps

open Callback (O Labels)
open TraceCut (Trial)
open Visibility
open Saturation (Form)

variable {Γ : Ctx} {a b : Ty} {e : Envs Γ} {B : Labels Γ} {R : Plan Γ}
  {x : Family a} {q : Bool} {t : Tm Γ a} {n : Nat}

def watches (B : Labels Γ) (R : Plan Γ) (t : Tm Γ a) (y : Family a) : Bool → Prop
  | true => Full a y
  | false => Partial a (hard B R t) y

theorem watch (l : Form t q) (v : Partial a (hard B R t) x) (h : Head t) :
    watches B R t x q := by
  cases q with
  | false => exact v
  | true =>
    change Long _ at l
    cases l with
    | base => exact v.whole
    | lam => cases h

theorem control (p : Permit B R e) (l : Form t q) (n : Nat) :
    watches B R t (obs e (fun k => edit k B R n t)) q := by
  induction t generalizing n q with
  | var x => exact watch l (p x n) (.var _)
  | con j => exact watch l (partial_bare (bare_const _ j)) (.con _)
  | app f t ih iu =>
    obtain ⟨g,h⟩ := form_app l
    apply watch l _ (.app g h)
    exact Partial.app (e := e) (q := hard B R f)
      (f := fun k => edit k B R n f)
      (v := fun k => edit k B R (n + (stops B f).toNat) t) n
      (ih p (q := false) g n) (iu p (q := true) h _)
  | @lam a Γ b t ih =>
    cases q with
    | false => change Head _ at l; cases l
    | true =>
      change Long _ at l
      cases l with
      | lam l =>
        constructor
        · intro d
          obtain ⟨ys,c,h⟩ := (ih (p.name a d) (q := true) l n).1 (d+1)
          exact ⟨ys,c,fun j v => congrArg Code.lam (h j v)⟩
        · intro w y s
          obtain ⟨v,u⟩ := Nat.max_le.mp w
          exact (ih (p.low (Nat.le_of_succ_le_succ v) s) (q := true) l n).2 u

def Constant (p : Trial Γ) : Envs Γ := fun _ => p.actual

theorem sparse {i : Nat} {t : Tm Γ (O i)} {p : Trial Γ}
    (h : Permit B R (Constant p)) (l : Long t) :
    ∃ L : List Nat, L.length ≤ heads (nf (sub p.give t)) ∧
      ∀ j, j ∉ L → Conv (sub p.give t) (sub p.give (edit (some j) B R 0 t)) := by
  obtain ⟨L,d,w⟩ := (control h (q := true) l 0).1 p.ctx.length
  have eq (k : Mode) :
      obs (Constant p) (fun m => edit m B R 0 t) k p.ctx.length =
        nf (sub p.give (edit k B R 0 t)) := (p.normal _).symm
  change L.length + 0 ≤ heads (obs (Constant p) (fun m => edit m B R 0 t) none p.ctx.length) at d
  rw [eq,uncut] at d
  refine ⟨L,d,?_⟩
  intro j v
  apply conv_iff.mpr
  have e := (eq none).symm.trans ((w j v).symm.trans (eq (some j)))
  rwa [uncut] at e

end Matching.StretchOps
