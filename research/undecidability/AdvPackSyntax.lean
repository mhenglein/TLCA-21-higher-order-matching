import AdvPackValues

/-! The fold uses one call of the unknown per item. Each returned
    function is shared between both tests at a positive row. -/
namespace Matching.Adversary.Arena.Code.Pack

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

def markTm (k : Kind) (h : Tm Γ A) : Tm Γ C :=
  .app h (numeral (match k with | .close => 2 | _ => 1))

def nextTm (k : Kind) (h : Tm Γ A) (x : Tm Γ C) : Tm Γ C :=
  match k with
  | .hit => .app h x
  | _ => x

def stepTm (k : Kind) (h : Tm Γ A) (x : Tm Γ C) : Tm Γ C :=
  let y := markTm k h
  passTm y (Powers.join (Powers.join y y) (nextTm k h x))

def link (k : Kind) : Tm Γ (Out ⇒ Target ⇒ Target) :=
  .lam (.lam (.lam
    (.app (.var (.vs (.vs .vz))) (.lam
      (.app (.var (.vs (.vs .vz))) (.lam
        (.app (.var (.vs (.vs .vz))) (stepTm k (.var (.vs .vz)) (.var .vz)))))))))

def unitTm : Tm Γ Target := .lam (.app (.var .vz) (numeral 2))

def add (B : Board (Fin d)) (P : Palette (Fin d)) (i : Item (Fin d))
    (t : Tm [Unknown d] Target) : Tm [Unknown d] Target :=
  .app (.app (link i.1) (call B P i.2 (.var .vz))) t

def collect (B : Board (Fin d)) (P : Palette (Fin d)) (l : List (Item (Fin d))) :=
  l.foldr (add B P) unitTm

theorem eval_step (k : Kind) (e : Assignment Counts Γ) (h : Tm Γ A) (x : Tm Γ C) :
    eval dark e (stepTm k h x) = applyStep k (eval dark e h) (eval dark e x) := by
  have a : eval dark e (markTm k h) = mark k (eval dark e h) := by
    cases k <;> exact congrArg (eval dark e h) (eval_n e _)
  have b : eval dark e (nextTm k h x) = next k (eval dark e h) (eval dark e x) := by
    cases k <;> rfl
  unfold stepTm
  rw [eval_pass]
  change pass (eval dark e (markTm k h)) (mult (mult (eval dark e (markTm k h))
    (eval dark e (markTm k h))) (eval dark e (nextTm k h x))) = _
  rw [a,b]
  rfl

theorem eval_link (k : Kind) (e : Assignment Counts Γ)
    (u : Model Out) (t : Model Target) (c : Model EndObs) :
    eval dark e (link k) u t c = u (fun h => t (fun x => c (applyStep k h x))) := by
  let r : Assignment Counts (EndObs :: Target :: Out :: Γ) :=
    extend c (extend t (extend u e))
  apply congrArg u
  funext h
  apply congrArg t
  funext x
  let s : Assignment Counts (C :: A :: EndObs :: Target :: Out :: Γ) :=
    extend x (extend h r)
  exact congrArg c (eval_step k s (.var (.vs .vz)) (.var .vz))

theorem eval_add (B : Board (Fin d)) (P : Palette (Fin d)) (i : Item (Fin d))
    (t : Tm [Unknown d] Target) (e : Assignment Counts [Unknown d]) (c : Model EndObs) :
    eval dark e (add B P i t) c =
      execute (engine B P) (e .vz) i.2 (fun h =>
        eval dark e t (fun x => c (applyStep i.1 h x))) := by
  change eval dark e (link i.1) (eval dark e (call B P i.2 (.var .vz))) (eval dark e t) c = _
  rw [eval_link,eval_call]
  rfl

theorem eval_collect (e : Assignment Counts [Unknown d])
    (p : ∀ r (k : Model Obs), execute (engine B P) (e .vz) r k = k (v r))
    (l : List (Item (Fin d))) (c : Model EndObs) :
    eval dark e (collect B P l) c = c (total v l) := by
  induction l generalizing c with
  | nil => exact congrArg c (eval_n (extend c e) 2)
  | cons i l ih =>
    change eval dark e (add B P i (collect B P l)) c = _
    rw [eval_add]
    exact (p i.2 _).trans (ih (fun x => c (applyStep i.1 (v i.2) x)))

end Matching.Adversary.Arena.Code.Pack
