import AdvBundle
import AdvAcceptancePlan
import AdvObserver
import AdvArenaBridgeSemantics

/-! A single equation. All probes apply the same unknown at a
fixed type. The two sides are built without any rigid constants. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

abbrev Target := EndObs ⇒ Ans
abbrev Unknown (d : Nat) := Goal (Box d)

def call (B : Board (Fin d)) (P : Palette (Fin d))
    (r : Row (Fin d) 1) (x : Tm Γ (Unknown d)) : Tm Γ Out :=
  let w := r.mode
  let g := r.slots none
  .app (.app (.app (.app (.app x (tokenTm w (r.slots (some 0)))) (haltTm B w))
    (actionTm B P w g (.put true))) (actionTm B P w g (.put false))) (actionTm B P w g .get)

def testBody (B : Board (Fin d)) (P : Palette (Fin d)) (i : Trial (Fin d)) :
    Tm [] (Unknown d ⇒ Target) :=
  .lam (.lam (.app (call B P i.row (.var (.vs .vz))) (.lam
    (.app (.var (.vs .vz)) (.app (.var .vz) (numeral i.input.num))))))

def leftTest (B : Board (Fin d)) (P : Palette (Fin d)) (i : Trial (Fin d)) :
    Tm [Unknown d] Target := .app (sub empty (testBody B P i)) (.var .vz)

def rightTest (i : Trial (Fin d)) : Tm [] Target := expected i.goal.num

def equation (B : Board (Fin d)) (P : Palette (Fin d)) : Problem :=
  ⟨[Unknown d],Bundle Target,bundle (leftTest B P) (trials B P),bundle rightTest (trials B P)⟩

def instanceOf (M : Queue.Machine m) : Problem := equation (board M) (canonical (m+6))

theorem eval_call (B : Board (Fin d)) (P : Palette (Fin d))
    (r : Row (Fin d) 1) (x : Tm Γ (Unknown d)) (e : Assignment Counts Γ) :
    eval dark e (call B P r x) = execute (engine B P) (eval dark e x) r := by
  let g := r.slots none
  let w := r.mode
  change eval dark e x (eval dark e (tokenTm w (r.slots (some 0))))
    (eval dark e (haltTm B w)) (eval dark e (actionTm B P w g (.put true)))
    (eval dark e (actionTm B P w g (.put false))) (eval dark e (actionTm B P w g .get)) = _
  erw [eval_token,eval_halt e B w g,eval_action,eval_action,eval_action]
  rfl

theorem eval_probe (B : Board (Fin d)) (P : Palette (Fin d))
    (i : Trial (Fin d)) (z : Tm [] (Unknown d)) :
    eval dark nil (.app (testBody B P i) z) observeEnd =
    execute (engine B P) (eval dark nil z) i.row (readAt i.input) := by
  let e : Assignment Counts [EndObs,Unknown d] :=
    extend observeEnd (extend (eval dark nil z) nil)
  apply congr (eval_call B P i.row (.var (.vs .vz)) e)
  funext y
  exact congrArg (fun v => observeEnd (y v))
    (eval_n (extend (a := A) y e) i.input.num)

theorem test_sub (B : Board (Fin d)) (P : Palette (Fin d)) (i)
    (σ : Sub [Unknown d] []) :
    sub σ (leftTest B P i) = .app (testBody B P i) (σ .vz) := by
  rw [leftTest,sub,Powers.closed_sub]
  rfl

end Matching.Adversary.Arena.Code
