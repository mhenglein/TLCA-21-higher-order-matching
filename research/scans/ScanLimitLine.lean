import ScanLimitEval

namespace Matching.Scan.Limit

open HOM.Computability
open HOM.Computability.Printing (eff_foldr)
open OneWorld (Point Move)
variable {A B X C : Type} {i : X → Data} {a b d : Ty} {k : Nat}
open HOM.PCP (Input reduce)
open HOM.Computability.Alphabet (inputCode)
open TypedSpines (arrows)
variable {g ts : List GT}

def showIn (c : Tab C) (u : Constants (Flat C)) : Render :=
  value c.tag (c.enc (u O 0)) ((c.fn c).enc (u D 1))

theorem shut (u : Constants (Flat C)) {b : GT} (x : GTm [] b)
    (p : Assignment (Flat C) (g.map mono)) (r : GroundConversion.Ren [] g) :
    eval u p (put (GroundConversion.ren x r)) = eval u (noneEnv C) (put x) := by
  let f : Ren [] (g.map mono) := fun j => nomatch j
  erw [put_ren x r f (fun j => nomatch j),eval_ren]
  congr 1
  funext _ j
  cases j

theorem feed (c : Tab C) (u : Constants (Flat C)) (xs : HOM.Inputs ts)
    (p : Assignment (Flat C) (g.map mono)) (v : GTm g (arrows ts)) :
    (outputs (showIn c u) xs).foldl get ((c.atTy (mono (arrows ts))).enc (eval u p (put v))) =
      c.enc (eval u p (put (HOM.Surface.feed v xs))) := by
  induction xs with
  | nil => rfl
  | @cons a ts x xs ih =>
    rw [HOM.Surface.feed,← ih,outputs,List.foldl_cons]
    have j : showIn c u x = _ := value_tag c u x
    rw [j]
    have k := get_app (a := mono a) (b := mono (arrows ts)) c (eval u p (put v))
      (eval u (noneEnv C) (put x))
    have h := shut u x p (fun j => nomatch j)
    congr 1
    exact k.trans (congrArg (fun z => (c.atTy (mono (arrows ts))).enc
      (eval u p (put v) z)) h.symm)

def accepts (z step v : Data) (row : List Data × Bool) :=
  decide (row.1.foldl get v = if row.2 then get step z else z)

theorem target (c : Tab C) (u : Constants (Flat C)) (r : HOM.Row ts) :
    (if r.target then get ((c.fn c).enc (u D 1)) (c.enc (u O 0)) else c.enc (u O 0)) =
      c.enc (eval u (noneEnv C) (item r).goal) := by
  cases r with | mk xs b =>
    erw [get_fn c c (u D 1) (u O 0)]
    cases b <;> rfl

theorem accepts_tag (c : Tab C) (u : Constants (Flat C)) (r : HOM.Row ts)
    (v : V C (mono (arrows ts))) :
    accepts (c.enc (u O 0)) ((c.fn c).enc (u D 1))
      ((c.atTy (mono (arrows ts))).enc v) (outputs (showIn c u) r.args,r.target) = true ↔
    eval u (extend v (noneEnv C)) (item r).input = eval u (noneEnv C) (item r).goal := by
  have d := feed (g := [arrows ts]) c u r.args (extend v (noneEnv C)) (.var .z)
  unfold accepts
  dsimp only
  erw [decide_eq_true_eq,target c u r,d]
  exact ⟨fun h => c.inj h,congrArg c.enc⟩

end Matching.Scan.Limit
