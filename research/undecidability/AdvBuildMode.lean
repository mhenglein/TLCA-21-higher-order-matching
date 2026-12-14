import AdvComputeMore
import AdvBuildBox

/-! Each family of root tests fixes the mode tag but can carry a
computed coordinate. Such families persist under nested list folds. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}

abbrev Channel (d : I → Nat) := ∀ i, Fin (d i)
abbrev Pixel (s : I → Raw) {d : I → Nat} (x : Channel d) :=
  Num s (fun i => (x i).val)

abbrev Modes (d : I → Nat) := ∀ i, Mode (Fin (d i))

inductive ModeOK (s : I → Raw) (d : I → Nat) : Modes d → Prop where
  | high : ModeOK s d (fun _ => .high)
  | low : ModeOK s d (fun _ => .low)
  | kill : ModeOK s d (fun _ => .kill)
  | game (b : Bool) : ModeOK s d (fun _ => .game b)
  | mix : ModeOK s d (fun _ => .mix)
  | same {x : Channel d} (p : Pixel s x) : ModeOK s d (fun i => .same (x i))
  | group {x : Channel d} (p : Pixel s x) : ModeOK s d (fun i => .group (x i))

theorem ModeOK.pull {t : J → Raw} {w : Modes d'} (h : ModeOK s d' w)
    (r : J → I) (u : Builds t (fun j => s (r j))) :
    ModeOK t (fun j => d' (r j)) (fun j => w (r j)) := by
  cases h with
  | high => exact .high
  | low => exact .low
  | kill => exact .kill
  | mix => exact .mix
  | game b => exact .game b
  | same k => exact .same (k.pull r u)
  | group k => exact .group (k.pull r u)

theorem pixel_eq {a b : Channel d'} (x : Pixel s a) (y : Pixel s b) :
    Bit s (fun i => decide (a i = b i)) :=
  (x.eq y).congr fun i => congrArg truth (by simp [Fin.ext_iff])

theorem ModeOK.bit_ok {w : Modes d'} {a b : Channel d'} (h : ModeOK s d' w)
    (x : Pixel s a) (y : Pixel s b) :
    Bit s (fun i => Arena.Paths.bit (w i) (a i) (b i)) := by
  cases h with
  | high | kill => exact Bit.fixed _ true
  | low => exact Bit.fixed _ false
  | game _ | mix => exact pixel_eq y x
  | same k => exact pixel_eq y k
  | @group c k =>
    have u := pixel_eq x k
    have v := pixel_eq y k
    refine ((u.and v).or (u.neg.and v.neg)).congr ?_
    intro i
    by_cases l : a i = c i <;> by_cases r : b i = c i <;> simp [Arena.Paths.bit,l,r]

end Matching.Adversary.Run.Print
