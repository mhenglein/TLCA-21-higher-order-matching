import AdvGateClosure

/-! Trace an input responsible for a change through a circuit.
At a fixed probe the selected input must itself fix both values. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {q : Demand D n} {f g : Wires D n}

abbrev Port (I : Type) := (I → Level) → Level
def feed (v : Port I) (w : I → Wire) : Wire := fun x => v (fun i => w i x)
def diag (v : Port I) : Wire := feed v (fun _ => id)
def Active (v : Port I) (i : I) := ∀ x, x i ≠ one → v x ≠ one
def Eligible (v : Port I) (i : I) := v (fun _ => one) = one ∧ Active v i

variable {v : Formula (Row D n) I} {r : Row D n} {w : I → Wire}

theorem shape_feed (p : Circuit (Gate B) v) (r : Row D n)
    (h : ∀ i, Shape (w i)) : Shape (feed (v r) w) := by
  induction p with
  | fixed => exact shape_fixed _
  | input i => exact h i
  | add => exact shape_plus _ _
  | mul _ _ a b => exact a.times b
  | apply k _ a => exact (k.shape r).comp a

theorem cold_start (p : Circuit (Gate B) v) {x} (h : v r x = one) :
    v r (fun _ => one) = one := by
  induction p with
  | fixed => exact h
  | input => rfl
  | add => exact (add_hot _ _ h).elim
  | mul _ _ a b =>
    obtain ⟨u,t⟩ := (mul_cold _ _).mp h
    exact (mul_cold _ _).mpr ⟨a u,b t⟩
  | @apply g v k _ a =>
    by_cases l : Open (g r)
    · have e : v r x = one := Classical.byContradiction fun s => (k.shape _).opens l s h
      exact (congrArg (g r) ((a e).trans e.symm)).trans h
    · dsimp only
      rw [(k.shape _).shut l]
      rfl

theorem trace_live (p : Circuit (Gate B) v) (h : Live (feed (v r) w)) :
    ∃ i, Active (v r) i ∧ Live (w i) ∧ (Fix (feed (v r) w) → Fix (w i)) := by
  induction p with
  | fixed => exact (h.2 h.1).elim
  | input i => exact ⟨i,fun _ k => k,h,id⟩
  | add => exact (add_hot _ _ h.1).elim
  | @mul u v _ _ a b =>
    rcases prod_live (f := feed (u r) w) (g := feed (v r) w) h with l|l
    · obtain ⟨i,x,y,z⟩ := a l
      refine ⟨i,fun s k e => x s k ((mul_cold _ _).mp e).1,y,fun e => z ?_⟩
      rcases factors (f := feed (u r) w) (g := feed (v r) w) e with ⟨q,_⟩|⟨q,_⟩
      · exact q
      · exact (q l.2).elim
    · obtain ⟨i,x,y,z⟩ := b l
      refine ⟨i,fun s k e => x s k ((mul_cold _ _).mp e).2,y,fun e => z ?_⟩
      rcases factors (f := feed (u r) w) (g := feed (v r) w) e with ⟨_,q⟩|⟨_,q⟩
      · exact (q l.2).elim
      · exact q
  | @apply g v k _ a =>
    obtain ⟨u,t⟩ := comp_live (k.shape r) (g := feed (v r) w) h
    obtain ⟨i,x,y,z⟩ := a t
    exact ⟨i,fun s l => (k.shape _).opens u.2 (x s l),y,
      fun e => z (comp_fixes (k.shape r) (g := feed (v r) w) e).2⟩

theorem trace_fix (p : Circuit (Gate B) v) (h : Fix (feed (v r) w)) :
    ∃ i, Eligible (v r) i ∧ Fix (w i) := by
  obtain ⟨i,k,_,t⟩ := trace_live p h.live
  exact ⟨i,⟨cold_start p h.1,k⟩,t h⟩

theorem diag_gate (p : Circuit (Gate B) v) : Gate B (fun r => diag (v r)) :=
  combine p (fun _ _ => id) (fun _ => gate_id B)

end Matching.Adversary.Arena.Paths
