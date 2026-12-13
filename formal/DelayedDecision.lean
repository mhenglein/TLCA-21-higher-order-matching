import InnerTest
import GroundDecision
import Dispatch

/-! Iterate the hidden return any finite number of times. The
    resulting problems have a computable bound for every target. -/
namespace Matching.Frontier.Delayed
open Examples Counting Recall GroundSite

def wrap : Tm [Y] D :=
  .lam (.app (.var (.vs .vz)) (.lam (.app (.var .vz)
    (.lam (.var (.vs (.vs .vz)))))))

def layer (i : Nat) : Nat → Expr [Y] 0
  | 0 => .leaf (.app (.var .vz) (tester i))
  | m+1 => .gate wrap (layer i m)

def circuit (m : Nat) := Expr.fork 5 (layer 1 m) (layer 2 m)

theorem constant (F : Frame) (x : F.Value A) : Demand.Valid F D (fun _ => x) := by
  apply Demand.arrow.mpr
  intro _
  refine ⟨rfl,?_⟩
  intro p c q
  exact ⟨[],(fun _ m => nomatch m),(fun _ m => nomatch m),Nat.zero_le _,fun _ _ => q⟩

theorem safe (z : Tm [] A) : Safe (.app wrap (sub empty z)) := by
  intro F
  let w := F.denote z
  have eq : F.denote (.lam (.app wrap (sub empty z))) =
      fun u => u (fun k => k (fun _ => w)) := by
    funext u
    change u (fun k => k (fun _ => eval F.interp (extend (Γ := []) u F.env) (sub empty z))) = _
    rw [eval_sub]
    have e : (fun {a} (j : Var [] a) =>
        eval F.interp (extend (Γ := []) (a := Y) u F.env) (empty j)) = @Frame.env F [] := by
      funext _ j
      cases j
    rw [e]
    rfl
  rw [eq]
  exact Demand.call (a := H) _ (Demand.call (a := D) _ (constant F _))

theorem regular (i m : Nat) : Regular (layer i m) := by
  induction m with
  | zero => exact fun F => Demand.call (a := H) _ (Demand.tester_valid F i)
  | succ _ ih => exact ⟨safe,ih⟩

theorem all_targets (m : Nat) (t : Tm [] A) :
    GroundSite.accepts (circuit m) t = true :=
  GroundSite.covers (show Regular (circuit m) from ⟨regular _ _,regular _ _⟩) t

theorem every_depth (m : Nat) (t : Tm [] A) :
    GroundSite.solve (circuit m) t = true ↔ Solvable (GroundSite.problem (circuit m) t) :=
  GroundSite.decision (all_targets m t)

theorem first_layer : Conv (term (circuit 1)) lhs := by
  have one (i : Nat) : Conv (term (layer i 1)) (repeatWith i) := by
    apply Conv.beta
  exact .app (.app (.refl _) (one 1)) (one 2)

def inputAt (t : Tm [] A) : Problem := ⟨[Y],A,lhs,t⟩
def limit (t : Tm [] A) := GroundSite.bound (circuit 1) t

theorem stopping (t : Tm [] A) (h : Solvable (inputAt t)) :
    Live.ExistsWidth (inputAt t) (limit t) := by
  obtain ⟨σ,s⟩ := h
  obtain ⟨τ,p,r⟩ := GroundSite.sufficient (all_targets 1 t)
    ⟨σ,(first_layer.subst σ).trans s⟩
  exact ⟨τ,((first_layer.subst τ).symm.trans p),r⟩

def decideTarget (t : Tm [] A) := Live.solve (inputAt t) (limit t)

theorem decision (t : Tm [] A) : decideTarget t = true ↔ Solvable (inputAt t) := by
  rw [decideTarget,Live.exact_width]
  exact ⟨fun ⟨σ,s,_⟩ => ⟨σ,s⟩,stopping t⟩

theorem test_bound (t : Tm [] A) (h : Solvable (inputAt t)) :
    Tested (inputAt t) (limit t) := direct (necessary (stopping t h))

end Matching.Frontier.Delayed
