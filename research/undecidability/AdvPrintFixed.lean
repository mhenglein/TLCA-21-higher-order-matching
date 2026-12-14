import AdvPrintPack

/-! Construct the exact syntax, including the one constant target. -/
namespace Matching.Adversary.Run.Print

open Source Run
open Arena Arena.Code Probe Arena.Paths
open Trim (C U A o)
open Powers (numeral)
open Run.Tree (node nil)
variable {I J X Y : Type} {s : I → Run.Tree} {d m n k : Nat} {Γ Δ : Ctx} {a b : Ty}
variable {f g t : I → Raw} {u v : I → Ty} {k' d' : I → Nat}
variable {c : I → Controller}
variable {x y : Channel (width c)} {u' : ∀ i, Both (width c i) → Raw}
open Colours (Hue)
variable {z : I → Raw} {mode : Modes (width c)}
open Probe.Level (one two)
variable {r : Rows c}

def compactR (level : Nat) (c : Controller) (l : List (Record c)) :=
  l.foldr (fun i v => app (recordR level c i) v) (closed Pack.unitTm (level+1))

theorem raw_collect (level : Nat) (c : Controller) (l : List (Record c)) :
    raw (Pack.collect (arena c) (palette c) l) (env level) (level+1) = compactR level c l := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    change raw (Pack.add (arena c) (palette c) i
      (Pack.collect (arena c) (palette c) t)) (env level) (level+1) = _
    rw [Pack.add,raw,raw,raw_call,ih]
    rcases i with ⟨k,r⟩
    cases k <;> rfl

theorem bCompact {level : Nat} {l : ∀ i, List (Record (c i))} (v : Records level s c l) :
    Builds s (fun i => compactR level (c i) (l i)) := by
  let fields := foldInput s (fun i => recordR level (c i)) (fun _ => @id Raw)
  have src := Builds.input fields
  exact v.foldr (B := fun _ => Raw) (fun _ => id) (fun _ => closed Pack.unitTm (level+1))
    (fun i j a => app (recordR level (c i) j) a)
    (Builds.const _ _) (bApp src.right.right src.right.left)

theorem bPackedInstance (h : Control s c) :
    Builds s (fun i => encode (Pack.fixed (c i).machine)) := by
  have names := (bUnknown (controlWidth h)).node (Builds.const _ nil)
  have t := (bCompact (bScript 0 h)).congr (fun i => (raw_collect 0 (c i) _).symm)
  have left := bApp (Builds.const _ (closed Pack.readout 1)) t
  exact names.node ((Builds.const _ (ty Pack.Result)).node
    (left.node (Builds.const _ (closed Pack.answer2 0))))

end Matching.Adversary.Run.Print
