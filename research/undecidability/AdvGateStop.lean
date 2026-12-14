import AdvMaskGate

/-! Stop is the only operation whose KILL row is always shut.
Its two negative tests force the register used at the game rows. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
abbrev Ports (D : Type) (n : Nat) := Formula (Row D n) D

variable {B : Board D} {q : Demand D n} {s t : Ports D n} {u : Wires D (n+2)}

def finalTable (g : Game D) (s : Port D) : Wire := feed s (fun i => pick (g.accept i))

def check (b : Level) : Wire := times id (fun _ => b)

theorem check_shape (b) : Shape (check b) := Shape.direct.times (shape_fixed _)
theorem check_open (b) : Open (check b) := fun h => id_fix.live.2 ((mul_cold _ _).mp h).1
theorem checked {b} (p : check b one = one) : b = one := ((mul_cold _ _).mp p).2

def stopAt [DecidableEq D] (B : Board D) : Mode D → Port D → Wire
  | .high, _ | .low, _ => id
  | .kill, _ => off
  | .mix, a => diag a
  | .same c, a => check (other c a two)
  | .group c, a => check (paired c a)
  | .game b, a => finalTable (B.game b) a

def stop [DecidableEq D] (B : Board D) (s : Ports D n) : Wires D n :=
  fun w => stopAt B w.mode (s w)

def Selected (s : Ports D n) (j : Name n) :=
  ∀ m, Single m → ∀ (v : Env D n) i, Eligible (s ⟨m,v⟩) i → i = v j

theorem reached (p : Circuit (Gate B) s) {b : Bool} {v : Env D n}
    {w : D → Wire} {j} (a : Selected s j) (h : Fix (feed (s (game b v)) w)) :
    Fix (w (v j)) := by
  obtain ⟨i,k,l⟩ := trace_fix p h
  exact (a _ (.game b) v i k) ▸ l

theorem accept_fix {b : Bool} (a : Fix (pick b)) : b = true := pick_live a.live

variable [DecidableEq D]

theorem stop_shape (p : Circuit (Gate B) s) (r : Row D n) : Shape (stop B s r) := by
  rcases r with ⟨m,v⟩
  cases m with
  | high | low => exact .direct
  | kill => exact .blank
  | mix => exact (diag_gate p).shape _
  | same | group => exact check_shape _
  | game => exact shape_feed p _ (fun _ => pick_shape _)

theorem stop_negative {r} (a : Neg r) : Open (stop B s r) := by
  cases a <;> exact check_open _

theorem stop_gate (T : Triple D) (p : Circuit (Gate B) s) : Gate B (stop B s) := by
  refine ⟨stop_shape p,?_,?_⟩
  · intro r w k _
    cases k with
    | low | high => exact id_fix.live.2
    | negative a => exact stop_negative a
    | same | group => exact check_open _
  · intro q h
    have a : Tests s :=
      ⟨fun v => h.yes (.mix v),fun c => checked (h.no (.same c)),
        fun c v => checked (h.no (.group c v))⟩
    obtain ⟨j,e⟩ := choose_slot T p a
    refine ⟨.stop j,fun b v k => ?_⟩
    have r : Fix (finalTable (B.game b) (s (game b v))) := h.yes (.game b v k)
    exact accept_fix (reached p e (w := fun i => pick ((B.game b).accept i)) r)

end Matching.Adversary.Arena.Paths
