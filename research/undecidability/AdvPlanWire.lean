import AdvEngine

/-! Evaluate a straight plan in any engine. In the numerical engine,
every branch supplies a genuine positive answer on positive inputs,
even when the game would reject that branch. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {a : Act}
  {s t : State d} {u : Replies d} {v : Port (Fin d)} {w : Children (Fin d)}

def interpret {T : Ty} (e : Engine D T) : {n : Nat} → Plan n → Row D n → Model A
  | _, .stop i, r => e.done r.mode (r.slots none) (e.token r.mode (r.slots i))
  | _, .step a i j w, r => e.join r.mode (r.slots none) a
      (e.token r.mode (r.slots i)) (e.token r.mode (r.slots j))
      (fun p => interpret e w (more r p))

def wire (B : Board (Fin d)) (P : Palette (Fin d)) : {n : Nat} → Plan n → Wires (Fin d) n
  | _, .stop i => stop B (literal i)
  | _, .step a i j w => step B P a (literal i) (literal j) (wire B P w)

theorem interpret_acts (B : Board (Fin d)) (P : Palette (Fin d)) (p : Plan n) (r : Row (Fin d) n) :
    Acts (wire B P p r) (interpret (engine B P) p r) := by
  induction p with
  | stop i => exact answer_acts (stop_acts (token_reads r.mode (r.slots i)) B r.mode)
  | step a i j w ih =>
    exact answer_acts (step_acts (token_reads r.mode (r.slots i))
      (token_reads r.mode (r.slots j)) (w := children (wire B P w) r)
      (u := fun z => interpret (engine B P) w (more r z)) (fun z => ih (more r z)) B P a r.mode)

theorem wire_hi (p : Plan n) : wire B P p (hi B) = id := by
  induction p with
  | stop => rfl
  | step _ _ _ _ h =>
    rw [wire,hi,step_canonical _ (Or.inl rfl)]
    exact h

theorem wire_lo (p : Plan n) : wire B P p (lo B) = id := by
  induction p with
  | stop => rfl
  | step _ _ _ _ h =>
    rw [wire,lo,step_canonical _ (Or.inr (Or.inl rfl))]
    exact h

theorem wire_kill (p : Plan n) : wire B P p (kill B) = off := by
  induction p with
  | stop => rfl
  | step _ _ _ _ h =>
    rw [wire,kill,step_canonical _ (Or.inr (Or.inr rfl))]
    exact h

theorem diag_literal (i : Name n) (x : Env (Fin d) n) :
    diag (literal i (mix x)) = id := funext fun _ => singleton_port .mix (x i) _

theorem wire_mix (p : Plan n) (x : Env (Fin d) n) : wire B P p (mix x) = id := by
  induction p with
  | stop i => exact diag_literal i x
  | step a i j w ih =>
    change diag (literal i (mix x)) ∘ diag (literal j (mix x)) ∘
      sequence (children (wire B P w) (mix x)) P.pairs = id
    rw [diag_literal,diag_literal]
    exact sequence_id (fun z => ih (bind x z)) _

end Matching.Adversary.Arena.Code
