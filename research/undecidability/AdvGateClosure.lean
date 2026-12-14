import AdvGate

/-! One factor works simultaneously in every required row. For
products it is picked at HIGH. For compositions it is picked at KILL. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {q : Demand D n} {f g : Wires D n}

theorem Gate.compose (p : Gate B f) (s : Gate B g) :
    Gate B (fun r => f r ∘ g r) := by
  constructor
  · exact fun _ => (p.shape _).comp (s.shape _)
  · intro r t k h
    obtain ⟨a,b⟩ := comp_live (p.shape _) h
    exact comp_opens (p.shape _) (p.transmit k a) (s.transmit k b)
  · intro q h
    have yes {r} (k : Hit B q r) := comp_fixes (p.shape _) (h.yes k)
    have no {r} (k : Neg r) := comp_cold (p.shape r)
      (p.transmit (.negative k) (yes .low).1.live) (g := g r) (h.no k)
    by_cases a : Open (f (kill B))
    · apply s.force q
      refine ⟨fun k => (yes k).2,fun k => (no k).2,?_⟩
      exact Classical.byContradiction fun b => comp_opens (p.shape _) a (g := g (kill B)) b h.close
    · exact p.force q ⟨fun k => (yes k).1,fun k => (no k).1,Classical.byContradiction a⟩

theorem Gate.product (p : Gate B f) (s : Gate B g) :
    Gate B (fun r => times (f r) (g r)) := by
  constructor
  · exact fun _ => (p.shape _).times (s.shape _)
  · intro r t k h
    exact prod_hot.mpr ((prod_live h).imp (p.transmit k) (s.transmit k))
  · intro q h
    have no {r} (k : Neg r) := (mul_cold _ _).mp (h.no k)
    have z := (mul_cold _ _).mp h.close
    rcases factors (h.yes .high) with ⟨_,b⟩|⟨a,_⟩
    · apply p.force q
      refine ⟨?_,fun k => (no k).1,z.1⟩
      intro r k
      rcases factors (h.yes k) with ⟨l,_⟩|⟨_,l⟩
      · exact l
      · exact (b (s.top k l.live)).elim
    · apply s.force q
      refine ⟨?_,fun k => (no k).2,z.2⟩
      intro r k
      rcases factors (h.yes k) with ⟨l,_⟩|⟨_,l⟩
      · exact (a (p.top k l.live)).elim
      · exact l

theorem combine {v : Formula (Row D n) I} (p : Circuit (Gate B) v)
    (w : I → Wires D n) (gates : ∀ i, Gate B (w i)) :
    Gate B (fun r x => v r (fun i => w i r x)) := by
  induction p with
  | fixed x => exact gate_fixed _ _
  | input i => exact gates i
  | add _ _ => exact gate_add _ _ _
  | mul _ _ a b => exact a.product b
  | apply k _ a => exact k.compose a

end Matching.Adversary.Arena.Paths
