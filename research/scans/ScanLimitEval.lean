import ScanLimitType
import ScanLimitPrint

namespace Matching.Scan.Limit

open HOM.Computability
variable {g : List GT} {a b : GT}

namespace TermData

abbrev Env (g : List GT) := ∀ {a}, GV g a → Data

def bind (x : Data) (e : Env g) : Env (a :: g)
  | _, .z => x
  | _, .s i => e i

def run (d z s : Data) : {g : List GT} → {a : GT} → GTm g a → Env g → Data
  | _, _, .var i, e => e i
  | _, _, .a, _ => z
  | _, _, .c, _ => s
  | _, _, .app t u, e => get (run d z s t e) (run d z s u e)
  | _, .arr a _, .lam t, e => build (tyTag d (mono a)) (fun x => run d z s t (bind x e))

theorem run_tag {C : Type} (c : Tab C) (u : Constants (Flat C)) (t : GTm g a)
    (e : Assignment (Flat C) (g.map mono)) (ρ : Env g)
    (h : ∀ {b} (j : GV g b), ρ j = (c.atTy (mono b)).enc (e (name j))) :
    run c.tag (c.enc (u O 0)) ((c.fn c).enc (u D 1)) t ρ =
      (c.atTy (mono a)).enc (eval u e (put t)) := by
  induction t with
  | var j => exact h j
  | a | c => rfl
  | app t v l r =>
    rw [run,l e ρ h,r e ρ h]
    exact get_app c (eval u e (put t)) (eval u e (put v))
  | @lam a g b t ih =>
    rw [run,ty_tag]
    refine build_fn (c.atTy (mono a)) (c.atTy (mono b)) _ (fun x => eval u (extend x e) (put t)) ?_
    intro x
    apply ih
    intro _ j
    cases j with
    | z => rfl
    | s i => exact h i

theorem run_eff {X : Type} {i : X → Data} {d z s : X → Data} (hd : Effective i id d)
    (hz : Effective i id z) (hs : Effective i id s) (t : GTm g a) (e : X → Env g)
    (he : ∀ {b} (j : GV g b), Effective i id (fun x => e x j)) :
    Effective i id (fun x => run (d x) (z x) (s x) t (e x)) := by
  induction t generalizing X with
  | var j => exact he j
  | a => exact hz
  | c => exact hs
  | app t v l r => exact eff_get (l hd hz hs e he) (r hd hz hs e he)
  | @lam a g b t ih =>
    apply eff_build (v := fun x y => run (d x) (z x) (s x) t (bind y (e x)))
      (eff_typeTag (mono a) hd)
    have p := eff_fst i id
    apply ih (eff_comp p hd) (eff_comp p hz) (eff_comp p hs) (fun x => bind x.2 (e x.1))
    intro _ j
    cases j with
    | z => exact eff_snd i id
    | s k => exact eff_comp p (he k)

end TermData

def value (dom z step : Data) : Render :=
  fun t => TermData.run dom z step t (fun j => nomatch j)

theorem value_eff {X : Type} {i : X → Data} {d z s : X → Data} (hd : Effective i id d)
    (hz : Effective i id z) (hs : Effective i id s) {a : GT} (t : GTm [] a) :
    Effective i id (fun x => value (d x) (z x) (s x) t) :=
  TermData.run_eff hd hz hs t (fun _ {_} j => nomatch j) (fun j => nomatch j)

theorem value_tag {C : Type} (c : Tab C) (u : Constants (Flat C)) {a : GT} (t : GTm [] a) :
    value c.tag (c.enc (u O 0)) ((c.fn c).enc (u D 1)) t =
      (c.atTy (mono a)).enc (eval u (noneEnv C) (put t)) :=
  TermData.run_tag c u t (noneEnv C) (fun j => nomatch j) (fun j => nomatch j)

end Matching.Scan.Limit
