import AdvPackBare
import AdvPrinter

/-! Print a sequence of calls, one per row. Each list cell holds
    a partially applied combinator ready for the right fold. -/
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

abbrev Record (c : Controller) := Pack.Item (Slot c.size)

def recordR (level : Nat) (c : Controller) (j : Record c) : Raw :=
  app (closed (Pack.link j.1) (level+1))
    (callR (arena c) (palette c) j.2.mode (j.2.slots none) (j.2.slots (some 0)) (name level) (level+1))

abbrev Records (level : Nat) (s : I → Raw) (c : I → Controller) (l : ∀ i, List (Record (c i))) :=
  Series s (fun i => recordR level (c i)) l

theorem bRecord (level : Nat) (h : Control s c) (v : RowOK s c r) (k : Pack.Kind) :
    Builds s (fun i => recordR level (c i) (k,r i)) :=
  bApp (Builds.const _ (closed (Pack.link k) (level+1)))
    (bCall h (Num.fixed s (level+1)) v.mode v.ghost v.start (Builds.const _ (name level)))

theorem bHitRows (level : Nat) (h : Control s c) :
    Records level s c (fun i => (acceptRows (arena (c i)) (palette (c i))).map (fun u => (.hit,u))) := by
  have g := ghostPixel h
  have high := bRecord level h (r := fun i => hi (arena (c i))) ⟨.high,g,g⟩ .hit
  have low := bRecord level h (r := fun i => lo (arena (c i))) ⟨.low,g,g⟩ .hit
  have game' := fun b => bRecord level h (r := fun i => game b (Arena.Code.start (arena (c i)) b))
    ⟨.game b,g,initPixel h b⟩ .hit
  simp only [acceptRows,profiles,List.map_cons,List.map_map]
  refine high.node (low.node ((game' false).node ((game' true).node ?_)))
  apply (bPairs (controlWidth h)).map
  have src := Builds.input (colorEnv s c)
  let j := fun t : Σ i, Both (width c i) => t.1
  exact bRecord level (c := fun t => c (j t))
    (r := fun t => mix (Arena.begin t.2.1 t.2.2))
    (h.along j src.left) ⟨.mix,src.right.left,src.right.right⟩ .hit

theorem bGuardGroup (level : Nat) (h : Control s c) (p : Pixel s x) :
    Records level s c (fun i => (.guard,same (x i)) ::
      ((profiles (palette (c i))).map (group (x i))).map (fun u => (.guard,u))) := by
  refine (bRecord level h (r := fun i => same (x i)) ⟨.same p,p,p⟩ .guard).node ?_
  simp only [profiles,List.map_map]
  apply (bPairs (controlWidth h)).map
  have src := Builds.input (colorEnv s c)
  let j := fun t : Σ i, Both (width c i) => t.1
  exact bRecord level (c := fun t => c (j t))
    (r := fun t => group (x (j t)) (Arena.begin t.2.1 t.2.2)) (h.along j src.left)
    ⟨.group (p.pull j src.left),src.right.left,src.right.right⟩ .guard

theorem bGuardRows (level : Nat) (h : Control s c) :
    Records level s c (fun i => (guardRows (palette (c i))).map (fun u => (.guard,u))) := by
  simp only [guardRows,List.map_flatMap,List.map_cons]
  apply (controlWidth h).finRange.flatMap
  have src := Builds.input (lookupEnv s (width c))
  let j := fun t : Σ i, Fin (width c i) => t.1
  have a : Control (lookupEnv s (width c)) (fun t => c (j t)) := h.along j src.left
  have p : Pixel (lookupEnv s (width c)) (d := fun t => width c (j t)) (fun t => t.2) :=
    src.right
  exact bGuardGroup level (c := fun t => c (j t)) (x := fun t => t.2) a p

theorem bScript (level : Nat) (h : Control s c) :
    Records level s c (fun i => Pack.script (arena (c i)) (palette (c i))) := by
  have g := ghostPixel h
  have b := bRecord level h (r := fun i => Paths.kill (arena (c i))) ⟨.kill,g,g⟩ .close
  exact b.node ((bHitRows level h).append (bGuardRows level h))

end Matching.Adversary.Run.Print
