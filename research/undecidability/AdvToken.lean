import AdvRecipeCounts

/-! A register represents a subset of the palette. Feed in one
argument per colour and multiply the selected entries. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

def fold (mul : X → X → X) (unit : X) (w : D → X) : List D → X
  | [] => unit
  | i :: l => mul (w i) (fold mul unit w l)

theorem fold_related {r : X → Y → Prop} {a : X → X → X} {b : Y → Y → Y}
    {e : X} {f : Y} {u : D → X} {v : D → Y}
    (h : r e f) (j : ∀ {x y z t}, r x z → r y t → r (a x y) (b z t))
    (k : ∀ i, r (u i) (v i)) (l) : r (fold a e u l) (fold b f v l) := by
  induction l with
  | nil => exact h
  | cons i _ ih => exact j (k i) ih

abbrev State (d : Nat) := Model (Box d)
abbrev Replies (d : Nat) := Fin d × Fin d → Model A

def select (m : Mode (Fin d)) (i : Fin d) (unit : X) (x : Fin d → X) :=
  fun j => if bit m i j then x j else unit

def port (m : Mode (Fin d)) (i : Fin d) : Port (Fin d) :=
  fun x => fold Level.mul one (select m i one x) (List.finRange d)

def tokenBody (m : Mode (Fin d)) (i : Fin d) : State d :=
  Probe.curry d (fun x => fold mult (count 1) (select m i (count 1) x) (List.finRange d))

def token (m : Mode (Fin d)) (i : Fin d) : State d := guardBox (tokenBody m i)

theorem body_reads (m : Mode (Fin d)) (i : Fin d) :
    Reads (port m i) (tokenBody m i) := by
  intro x
  rw [tokenBody,offer_curry,port]
  apply fold_related Means.unit Means.mul
  intro j
  unfold select
  split
  · exact Means.id _
  · exact Means.unit

theorem token_reads (m : Mode (Fin d)) (i : Fin d) :
    Reads (port m i) (token m i) := by
  intro x
  obtain ⟨j,q,s⟩ := body_reads m i x
  rw [token,offer_guard,q,clean_count]
  exact ⟨j,rfl,s⟩

def literal (i : Name n) : Ports (Fin d) n := fun r => port r.mode (r.slots i)

theorem mask_circuit (B : Board (Fin d)) (i : Name n) :
    Circuit (Gate B) (literal i) := by
  have p (l : List (Fin d)) : Circuit (Gate (n := n) B)
      (fun r x => fold Level.mul one (select r.mode (r.slots i) one x) l) := by
    induction l with
    | nil => exact .fixed one
    | cons j _ ih =>
      have a : (fun (r : Row (Fin d) n) (x : Fin d → Level) =>
        select r.mode (r.slots i) one x j) = fun r x => mask i j r (x j) := by
        funext r x
        unfold select mask pick
        split <;> rfl
      have b := Circuit.apply (gate_mask B i j) (Circuit.input (I := Fin d) j)
      rw [← a] at b
      exact b.mul ih
  exact p _

theorem token_view (B : Board (Fin d)) (i : Name n) :
    View (Gate B) (fun r => tokenBody r.mode (r.slots i)) :=
  Or.inr (Or.inr ⟨_,mask_circuit B i,fun _ => body_reads _ _⟩)

end Matching.Adversary.Arena.Code
