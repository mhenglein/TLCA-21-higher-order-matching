import AdvAnswerView

/-! Terms for the numerical tests. All indices in these small
combinators are local. No rigid symbol occurs in them. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}

def cleanTm : Tm Γ (C ⇒ C) :=
  .lam (.lam (.lam (.app (.app (.var (.vs (.vs .vz))) (.lam (.var .vz)))
    (.app (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))) (.var .vz)))))

def watchTm (n : Nat) : Tm Γ (C ⇒ C ⇒ C) :=
  .lam (.lam (.lam (.lam
    (Powers.word (.app (.var (.vs (.vs (.vs .vz)))) (.lam (.var .vz)))
      (.app (.app (.var (.vs (.vs (.vs .vz))))
        (.lam (.app (.app (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz))))
          (.var (.vs .vz))))) (.var .vz)) n))))

def passTm (v u : Tm Γ C) : Tm Γ C := .app (.app (watchTm 1) v) u
def testTm (v u : Tm Γ C) : Tm Γ C := .app (.app (watchTm 3) v) u

def marksTm : {d : Nat} → (Fin d → Tm Γ C) → Tm Γ C → Tm Γ C
  | 0, _, u => u
  | _+1, x, u => testTm (x 0) (marksTm (fun i => x i.succ) u)

theorem eval_n (e : Assignment Counts Γ) (n) : eval dark e (numeral n) = count n :=
  funext fun _ => funext (Powers.eval_numeral _ _ _ _)

theorem eval_clean (e : Assignment Counts Γ) (u : Tm Γ C) :
    eval dark e (.app cleanTm u) = clean (eval dark e u) := rfl

theorem eval_pass (e : Assignment Counts Γ) (p u : Tm Γ C) :
    eval dark e (passTm p u) = pass (eval dark e p) (eval dark e u) := rfl

theorem eval_test (e : Assignment Counts Γ) (p u : Tm Γ C) :
    eval dark e (testTm p u) = Probe.test (eval dark e p) (eval dark e u) := rfl

theorem eval_marks (e : Assignment Counts Γ) (x : Fin d → Tm Γ C) (u : Tm Γ C) :
    eval dark e (marksTm x u) = marks (fun i => eval dark e (x i)) (eval dark e u) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    exact congrArg (Probe.test (eval dark e (x 0))) (ih (fun i => x i.succ))

theorem weaken (e : Assignment Counts Γ) (x : Model a) (t : Tm Γ b) :
    eval dark (extend x e) (ren shift t) = eval dark e t := by
  rw [eval_ren]
  rfl

theorem eval_const (e : Assignment Counts Γ) (t : Tm [] a) :
    eval dark e (sub empty t) = eval dark nil t := by
  rw [eval_sub]
  congr 1
  funext _ i
  cases i

end Matching.Adversary.Arena.Code
