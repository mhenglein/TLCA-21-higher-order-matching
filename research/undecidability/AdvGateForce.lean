import AdvGateStep

/-! The child inherits all calibrations. It must also pass every
game profile reached from the parent's fixed choice of registers. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {P : Palette D} {q : Demand D n} {s t : Ports D n}
  {u : Wires D (n+2)} {a : Act} {j k : Name n}

def advance (B : Board D) (q : Demand D n) (a : Act) (j k : Name n) : Demand D (n+2) :=
  fun b v => ∃ x r z, q b x ∧ (B.game b).next a (x j) (x k) = some r ∧ v = bind x (r z)

def Forward (B : Board D) (q : Demand D n) (a : Act) (j k : Name n) (u : Wires D (n+2)) :=
  ∀ i v, q i v → ∃ f, (B.game i).next a (v j) (v k) = some f ∧
    ∀ z, Fix (u (game i (bind v (f z))))

theorem Forward.yes (d : Forward B q a j k u) {i v} (e : advance B q a j k i v) :
    Fix (u (game i v)) := by
  obtain ⟨x,r,z,h,l,rfl⟩ := e
  obtain ⟨f,m,t⟩ := d i x h
  cases Option.some.inj (l.symm.trans m)
  exact t _

theorem Forward.won (d : Forward B q a j k u) (e : Winning B (advance B q a j k)) :
    Winning B q := by
  obtain ⟨p,h⟩ := e
  refine ⟨.step a j k p,?_⟩
  intro b v r
  obtain ⟨f,m,_⟩ := d b v r
  exact ⟨f,m,fun z => h _ _ ⟨v,f,z,r,m,rfl⟩⟩

variable [DecidableEq D]

theorem at_same (h : Pass B q (step B P a s t u)) (c : D) :
    (other c (s (same c)) two = one ∧ other c (t (same c)) two = one) ∧
      u (same c) one = one := by
  obtain ⟨x,y⟩ := verified (h.no (.same c))
  refine ⟨x,?_⟩
  unfold same
  rw [← more_constant (n := n)]
  exact y

theorem at_group (h : Pass B q (step B P a s t u)) (c : D) (v : Env D n) :
    (paired c (s (group c v)) = one ∧ paired c (t (group c v)) = one) ∧
      ∀ i, u (group c (bind v i)) one = one := by
  obtain ⟨x,y⟩ := verified (h.no (.group c v))
  exact ⟨x,fun i => product_cold y i (P.covers i)⟩

theorem at_mix (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : Gate B u) (h : Pass B q (step B P a s t u)) (v : Env D n) :
    Fix (diag (s (mix v))) ∧ Fix (diag (t (mix v))) ∧
      ∀ i, Fix (u (mix (bind v i))) :=
  mixed_fix (P := P) (r := mix v) (w := children u (mix v)) b c (child_shape p (mix v)) (h.yes (.mix v))

theorem propagate (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : Gate B u) (h : Pass B q (step B P a s t u)) (d : Forward B q a j k u) :
    Pass B (advance B q a j k) u := by
  constructor
  · intro r l
    cases l with
    | high =>
      have y := h.yes .high
      unfold hi at *
      rw [step_canonical _ (Or.inl rfl)] at y
      exact y
    | low =>
      have y := h.yes .low
      unfold lo at *
      rw [step_canonical _ (Or.inr (Or.inl rfl))] at y
      exact y
    | mix v =>
      obtain ⟨w,i,rfl⟩ := split v
      exact (at_mix b c p h w).2.2 i
    | game _ _ e => exact d.yes e
  · intro r l
    cases l with
    | same x => exact (at_same h x).2
    | group x v =>
      obtain ⟨w,i,rfl⟩ := split v
      exact (at_group h x w).2 i
  · have y := h.close
    unfold kill at *
    rw [step_canonical _ (Or.inr (Or.inr rfl))] at y
    exact y

theorem step_gate (P : Palette D) (a : Act)
    (b : Circuit (Gate B) s) (c : Circuit (Gate B) t) (p : Gate B u) :
    Gate B (step B P a s t u) := by
  refine ⟨step_shape b c p,step_transmit b c p,?_⟩
  intro q h
  have tests : Tests s := ⟨fun v => (at_mix b c p h v).1,fun x => (at_same h x).1.1,
    fun x v => (at_group h x v).1.1⟩
  have testt : Tests t := ⟨fun v => (at_mix b c p h v).2.1,fun x => (at_same h x).1.2,
    fun x v => (at_group h x v).1.2⟩
  obtain ⟨j,e⟩ := choose_slot P.triple b tests
  obtain ⟨k,f⟩ := choose_slot P.triple c testt
  have d : Forward B q a j k u :=
    fun i v y => table_fix b c (child_shape p (game i v)) e f (h.yes (.game i v y))
  exact d.won (p.force _ (propagate b c p h d))

end Matching.Adversary.Arena.Paths
