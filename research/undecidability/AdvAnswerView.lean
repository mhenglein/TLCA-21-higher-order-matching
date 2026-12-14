import AdvAnswer

/-! Uniform failure and zero cases do not depend on which child
is later inspected. In the positive case use the gate proof. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
abbrev Terms (d n : Nat) := Row (Fin d) n → State d
abbrev Results (d n : Nat) := Row (Fin d) n → Model A

variable {B : Board (Fin d)} {P : Palette (Fin d)} {a : Act}
  {s t : Terms d n} {u : Results d (n+2)} {v : Results d n}

def Response (B : Board (Fin d)) (v : Results d n) := View (d := 1) (Gate B) v

theorem response_of_gate {f : Wires (Fin d) n} (p : Gate B f)
    (h : ∀ r, Acts (f r) (v r)) : Response B v :=
  Or.inr (Or.inr ⟨_,Circuit.apply p (.input (0 : Fin 1)),fun r x => h r (x 0)⟩)

theorem extract_gate {f : Formula (Row (Fin d) n) (Fin 1)}
    (p : Circuit (Gate B) f) (h : Positive (d := 1) v f) :
    ∃ w, Gate B w ∧ ∀ r, Acts (w r) (v r) :=
  ⟨_,diag_gate p,fun r i => h r (fun _ => i)⟩

theorem watch_fail {x : Row (Fin d) n → Model C} (h : ∀ r y, x r id y = none) :
    Response B (fun r => watch (x r) (v r)) := by
  left
  intro r i y
  exact h _ _

theorem watch_zero {x : Row (Fin d) n → Model C} (h : ∀ r, x r = count 0) :
    Response B (fun r => watch (x r) (v r)) := by
  right; left
  intro r i
  dsimp only [ValueAt]
  rw [h]
  rfl

theorem watch_success {x : Row (Fin d) n → Model C}
    (h : ∀ r, ∃ i : Pos, x r = count i.val) (p : Response B v) :
    Response B (fun r => watch (x r) (v r)) := by
  have k : (fun r => watch (x r) (v r)) = v := funext fun _ => watch_ok (h _) _
  rw [k]
  exact p

theorem watch_state (p : View (Gate B) s)
    (k : ∀ f, Circuit (Gate B) f → (∀ r, Reads (f r) (s r)) → Response B v) :
    Response B (fun r => watch (sample (s r)) (v r)) := by
  rcases p with h|h|⟨f,q,h⟩
  · exact watch_fail (fun r => h r (fun _ => number one))
  · exact watch_zero (fun r => h r (fun _ => number one))
  · exact watch_success (fun r => sample_ok (h r)) (k f q h)

theorem watch_child (p : Response B u)
    (k : ∀ f, Gate B f → (∀ r, Acts (f r) (u r)) → Response B v) :
    Response B (fun r => watch (u (more r (B.ghost,B.ghost)) (count 1)) (v r)) := by
  rcases p with h|h|⟨f,q,h⟩
  · exact watch_fail (fun r => h (more r (B.ghost,B.ghost)) (fun _ => number one))
  · exact watch_zero (fun r => h (more r (B.ghost,B.ghost)) (fun _ => number one))
  · obtain ⟨w,l,e⟩ := extract_gate q h
    refine watch_success ?_ (k w l e)
    intro r
    obtain ⟨i,z,_⟩ := e (more r (B.ghost,B.ghost)) (number one)
    exact ⟨i,z⟩

theorem stop_view (T : Triple (Fin d)) (p : View (Gate B) s) :
    Response B (fun r => stopRaw B r.mode (s r)) := by
  unfold stopRaw
  apply watch_state p
  intro f k h
  apply response_of_gate (stop_gate T k)
  intro r
  have l := stop_acts (h r) B r.mode
  unfold stopRaw at l
  erw [watch_ok (sample_ok (h r))] at l
  exact l

theorem step_view (P : Palette (Fin d)) (a) (p : View (Gate B) s)
    (q : View (Gate B) t) (k : Response B u) :
    Response B (fun r => stepRaw B P a r.mode (s r) (t r) (fun i => u (more r i))) := by
  unfold stepRaw
  apply watch_state p
  intro f b h
  apply watch_state q
  intro g c l
  apply watch_child k
  intro w z j
  apply response_of_gate (step_gate P a b c z)
  intro r
  have m := step_acts (h r) (l r) (w := children w r) (u := fun i => u (more r i))
    (fun i => j (more r i)) B P a r.mode
  unfold stepRaw at m
  have e := child_ok (w := children w r) (u := fun i => u (more r i))
    (fun i => j (more r i)) (B.ghost,B.ghost)
  erw [watch_ok (sample_ok (h r)),watch_ok (sample_ok (l r)),watch_ok e] at m
  exact m

end Matching.Adversary.Arena.Code
