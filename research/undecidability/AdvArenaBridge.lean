import AdvArena

/-! A finite arena presentation of the two queue games.

The arena keeps one distinguished ghost value, three colour values, and
the common state slots.  A put binds a colour and a state. A get binds the
ghost and a state.  The latter is the extra name needed to align the two
environments while retaining the queue pattern.
-/
namespace Matching.Adversary.Arena

open Colours (Hue)
open Matching.Adversary.Queue

abbrev Slot (m : Nat) := Fin (m + 9)

def stateSlot (m : Nat) (i : Fin (m + 5)) : Slot m :=
  ⟨i.val, by omega⟩

def hueSlot (m : Nat) (i : Hue) : Slot m :=
  ⟨m + 5 + i.val, by omega⟩

def ghostSlot (m : Nat) : Slot m :=
  ⟨m + 8, by omega⟩

def stateCode {α : Type} {m : Nat} (r : Representation α (m + 5)) (s : α) : Slot m :=
  stateSlot m (r.pack s)

def hueCode (m : Nat) (i : Hue) : Slot m := hueSlot m i

def decodeState {α : Type} {m : Nat} (r : Representation α (m + 5))
    (d : Slot m) : Option α :=
  if h : d.val < m + 5 then some (r.unpack ⟨d.val, h⟩) else none

def decodeHue {m : Nat} (d : Slot m) : Option Hue :=
  if _h : d.val = m + 5 then some 0
  else if _h : d.val = m + 6 then some 1
  else if _h : d.val = m + 7 then some 2
  else none

def queueGame {α : Type} {m : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) : Game (Slot m) where
  initial := stateCode r g.start
  accept := fun d =>
    match decodeState r d with
    | some s => g.ok s
    | none => false
  next := fun a s t =>
    match a with
    | .put b =>
        match decodeState r s with
        | none => none
        | some q => some (fun d =>
            let z := g.put q b d
            (hueCode m z.1, stateCode r z.2))
    | .get =>
        match decodeState r s, decodeHue t with
        | some q, some i => some (fun _ => (ghostSlot m, stateCode r (g.get q i)))
        | _, _ => none

def board (M : Queue.Machine m) : Board (Slot m) where
  ghost := ghostSlot m
  game := fun b => if b then
    queueGame (Queue.dataRep M) (Queue.dataGame M)
  else
    queueGame (Queue.fifoRep m) Queue.stamp

theorem decodeState_code {α : Type} {m : Nat} (r : Representation α (m + 5)) (s : α) :
    decodeState r (stateCode r s) = some s := by
  unfold decodeState stateCode stateSlot
  simp [r.left]

theorem decodeHue_code {m : Nat} (i : Hue) : decodeHue (hueCode m i) = some i := by
  unfold decodeHue hueCode hueSlot
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases i using Fin.cases with
      | zero => simp
      | succ i => exact Fin.elim0 i

theorem decodeState_hue {α : Type} {m : Nat} (r : Representation α (m + 5)) (i : Hue) :
    decodeState r (hueCode m i) = none := by
  unfold decodeState hueCode hueSlot
  simp

theorem decodeState_ghost {α : Type} {m : Nat} (r : Representation α (m + 5)) :
    decodeState r (ghostSlot m) = none := by
  unfold decodeState ghostSlot
  simp

theorem decodeHue_state {α : Type} {m : Nat} (r : Representation α (m + 5)) (s : α) :
    decodeHue (stateCode r s) = none := by
  unfold decodeHue stateCode stateSlot
  change (if _h : (r.pack s).val = m + 5 then some 0
    else if _h : (r.pack s).val = m + 6 then some 1
    else if _h : (r.pack s).val = m + 7 then some 2 else none) = none
  have hp := (r.pack s).isLt
  have h5 : ¬ (r.pack s).val = m + 5 := by omega
  have h6 : ¬ (r.pack s).val = m + 6 := by omega
  have h7 : ¬ (r.pack s).val = m + 7 := by omega
  simp [h5,h6,h7]

theorem decodeHue_ghost {m : Nat} : decodeHue (ghostSlot m) = none := by
  unfold decodeHue ghostSlot
  simp

theorem queueGame_initial {α : Type} {m : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) : (queueGame r g).initial = stateCode r g.start := rfl

theorem queueGame_accept_code {α : Type} {m : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) (s : α) : (queueGame r g).accept (stateCode r s) = g.ok s := by
  simp [queueGame,decodeState_code]

theorem queueGame_accept_ghost {α : Type} {m : Nat} (r : Representation α (m + 5))
    (g : Queue.Game α) : (queueGame r g).accept (ghostSlot m) = false := by
  simp [queueGame,decodeState_ghost]

end Matching.Adversary.Arena
