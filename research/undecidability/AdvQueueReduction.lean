import AdvQueuePlay

/-! A single positive matching instance for each binary queue machine.
The witness condition is external to the equation. -/
namespace Matching.Adversary.Queue

open Trim
open Powers (fixes)

variable {m : Nat}

def index : Cursor → Fin 5
  | none => 0
  | some (false,false) => 1
  | some (false,true) => 2
  | some (true,false) => 3
  | some (true,true) => 4

def decodeCursor : Nat → Cursor
  | 1 => some (false,false)
  | 2 => some (false,true)
  | 3 => some (true,false)
  | 4 => some (true,true)
  | _ => none

def fifoRep (m : Nat) : Representation Cursor (m+5) where
  pack x := (index x).castLE (by omega)
  unpack i := decodeCursor i.val
  left x := by
    rcases x with _|⟨a,b⟩
    · rfl
    · cases a <;> cases b <;> rfl

def dataRep (M : Machine m) : Representation (Fin m) (m+5) where
  pack x := x.castAdd 5
  unpack i := if h : i.val < m then ⟨i.val,h⟩ else M.start
  left x := by simp

abbrev Q (m : Nat) := State (m+5)

def zeroState (m : Nat) : Tm [] (Q m) := atState ⟨0,by omega⟩

def games (M : Machine m) : List (Test (Q m)) :=
  [gameTest (fifoRep m) fifo,gameTest (dataRep M) (dataGame M)]

def matching (M : Machine m) := problem (zeroState m) (games M)

def admitsScript (M : Machine m) :=
  ∃ w : Script 0, Solves (matching M) (push (program (Q m) w) empty)

theorem plays {w : Script 0} {p : Plan 0} (rep : Represents w p) (M : Machine m) :
    Solves (matching M) (push (program (Q m) w) empty) ↔ won fifo p ∧ won (dataGame M) p := by
  rw [show Solves (matching M) _ = solves (zeroState m) (games M) (program (Q m) w) from rfl,
    verify, games, List.forall_mem_cons, List.forall_mem_cons,game_test _ _ rep,game_test _ _ rep]
  exact ⟨fun ⟨_,a,b,_⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨valid rep,a,b,fun _ h => nomatch h⟩⟩

/-- Both directions allow arbitrary read arguments over the registers.
A successful run always admits a literal-register witness as well. -/
theorem reduction (M : Machine m) : acceptsQueue M ↔ admitsScript M := by
  rw [commonPlan]
  constructor
  · rintro ⟨p,h,d⟩
    exact ⟨literal p,(plays (realizes p) M).mpr ⟨h,d⟩⟩
  · rintro ⟨w,h⟩
    have a := ((verify (zeroState m) (games M) w).mp h).1
    obtain ⟨p,k⟩ := extract _ a
    exact ⟨p,(plays k M).mp h⟩

end Matching.Adversary.Queue
