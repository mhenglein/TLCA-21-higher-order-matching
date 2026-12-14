import AdvGateChoice

/-! A singleton and its complement are the two probes used for
colour c. Composing them detects two incompatible active colours. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {q : Demand D n} {f g : Wires D n}

variable [DecidableEq D] {v : Formula (Row D n) D}

def only (c i : D) : Wire := if i = c then id else off
def rest (c i : D) : Wire := if i = c then off else id

def first (c : D) (a : Port D) := feed a (only c)
def other (c : D) (a : Port D) := feed a (rest c)
def paired (c : D) (a : Port D) := first c a (other c a two)

theorem gate_first (p : Circuit (Gate B) v) (c : D) :
    Gate B (fun r => first c (v r)) := by
  apply combine p (fun i _ => only c i)
  intro i
  unfold only
  split
  · exact gate_id _
  · exact gate_fixed _ _

theorem gate_other (p : Circuit (Gate B) v) (c : D) :
    Gate B (fun r => other c (v r)) := by
  apply combine p (fun i _ => rest c i)
  intro i
  unfold rest
  split
  · exact gate_fixed _ _
  · exact gate_id _

theorem Eligible.first {a : Port D} {c : D} (h : Eligible a c) : Live (first c a) := by
  constructor
  · have k : (fun i => only c i one) = fun _ => one := by
      funext i
      unfold only
      split <;> rfl
    unfold Paths.first feed
    rw [k]
    exact h.1
  · exact h.2 _ (by simp [only])

theorem Eligible.other {a : Port D} {c i : D} (h : Eligible a i) (k : i ≠ c) :
    Live (other c a) := by
  constructor
  · have l : (fun i => rest c i one) = fun _ => one := by
      funext j
      unfold rest
      split <;> rfl
    unfold Paths.other feed
    rw [l]
    exact h.1
  · exact h.2 _ (by simp [rest,k])

structure Tests (v : Formula (Row D n) D) : Prop where
  mixed : ∀ u, Fix (diag (v (mix u)))
  sameAt : ∀ c, other c (v (same c)) two = one
  groupAt : ∀ c u, paired c (v (group c u)) = one

theorem forced_same (p : Circuit (Gate B) v) (h : Tests v) (c i : D)
    (a : Eligible (v (mix (constant c))) i) : i = c :=
  Classical.byContradiction fun k => (gate_other p c).transmit (.same c) (a.other k) (h.sameAt c)

theorem forced_group (p : Circuit (Gate B) v) (h : Tests v)
    {m l : Mode D} (s : Single m) (t : Single l) (u w : Env D n) (c i : D)
    (a : Eligible (v ⟨m,u⟩) c) (b : Eligible (v ⟨l,w⟩) i)
    (e : ∀ j, u j = c ↔ w j = c) : i = c := by
  apply Classical.byContradiction
  intro k
  have x := (gate_first p c).transmit (.group s c u w e) a.first
  have y := (gate_other p c).transmit (.group t c w w (fun _ => Iff.rfl)) (b.other k)
  exact ((gate_first p c).shape (group c w)).opens x y (h.groupAt c w)

theorem choose_slot (t : Triple D) (p : Circuit (Gate B) v) (h : Tests v) :
    ∃ j : Name n, ∀ m, Single m → ∀ (u : Env D n) i, Eligible (v ⟨m,u⟩) i → i = u j := by
  have g (u) : ∃ i, Eligible (v (mix u)) i := by
    obtain ⟨i,a,_⟩ := trace_fix p (r := mix u) (w := fun _ => id) (h.mixed u)
    exact ⟨i,a⟩
  let k (u) := Classical.choose (g u)
  have a (u) : Eligible (v (mix u)) (k u) := Classical.choose_spec (g u)
  have l : Rule k := by
    constructor
    · exact fun c => forced_same p h c _ (a _)
    · intro u w c e r
      subst c
      exact forced_group p h .mix .mix u w _ _ (a u) (a w) r
  obtain ⟨j,z⟩ := l.position t
  refine ⟨j,fun _ s u i b => ?_⟩
  exact (forced_group p h .mix s u u _ i (a u) b (fun _ => Iff.rfl)).trans (z u)

end Matching.Adversary.Arena.Paths
