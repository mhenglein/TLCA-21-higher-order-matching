import AdvBuildTest

/-! Compute the whole ordered list, including the colour profiles. -/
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

def acceptedR (c : Controller) : List (CaseOf c) :=
  (acceptRows (arena c) (palette c)).flatMap doublet

def guardedR (c : Controller) : List (CaseOf c) :=
  (guardRows (palette c)).map (fun r => ⟨r,one,one⟩)

abbrev colorEnv (s : I → Raw) (c : I → Controller) :=
  mapInput s (fun i (j : Both (width c i)) => pairCode j)

theorem bMixed (h : Control s c) :
    Suite s c (fun i => ((profiles (palette (c i))).map mix).flatMap doublet) := by
  simp only [profiles,List.map_map,List.flatMap_map]
  apply (bPairs (controlWidth h)).flatMap
  have src := Builds.input (colorEnv s c)
  let j := fun t : Σ i, Both (width c i) => t.1
  exact bDoublet (c := fun t => c (j t))
    (r := fun t => mix (Arena.begin t.2.1 t.2.2))
    (h.along j src.left) ⟨.mix,src.right.left,src.right.right⟩

theorem bGrouped (h : Control s c) (p : Pixel s x) :
    Suite s c (fun i => ((profiles (palette (c i))).map (group (x i))).map
      (fun r => ⟨r,one,one⟩)) := by
  simp only [profiles,List.map_map]
  apply (bPairs (controlWidth h)).map
  have src := Builds.input (colorEnv s c)
  let j := fun t : Σ i, Both (width c i) => t.1
  exact bTest (c := fun t => c (j t))
    (r := fun t => group (x (j t)) (Arena.begin t.2.1 t.2.2)) (h.along j src.left)
    ⟨.group (p.pull j src.left),src.right.left,src.right.right⟩ one one

theorem bAccepted (h : Control s c) : Suite s c (fun i => acceptedR (c i)) := by
  have g := ghostPixel h
  have hi' := bDoublet h (r := fun i => hi (arena (c i))) ⟨.high,g,g⟩
  have lo' := bDoublet h (r := fun i => lo (arena (c i))) ⟨.low,g,g⟩
  have game' := fun b => bDoublet h (r := fun i => game b (Arena.Code.start (arena (c i)) b))
    ⟨.game b,g,initPixel h b⟩
  exact hi'.append (lo'.append ((game' false).append ((game' true).append (bMixed h))))

theorem bOneGroup (h : Control s c) (p : Pixel s x) :
    Suite s c (fun i => ⟨same (x i),one,one⟩ ::
      ((profiles (palette (c i))).map (group (x i))).map (fun r => ⟨r,one,one⟩)) :=
  (bTest h (r := fun i => same (x i)) ⟨.same p,p,p⟩ one one).node (bGrouped h p)

theorem bGuarded (h : Control s c) : Suite s c (fun i => guardedR (c i)) := by
  simp only [guardedR,guardRows,List.map_flatMap,List.map_cons]
  apply (controlWidth h).finRange.flatMap
  have src := Builds.input (lookupEnv s (width c))
  let j := fun t : Σ i, Fin (width c i) => t.1
  have a : Control (lookupEnv s (width c)) (fun t => c (j t)) := h.along j src.left
  have p : Pixel (lookupEnv s (width c)) (d := fun t => width c (j t)) (fun t => t.2) :=
    src.right
  exact bOneGroup (c := fun t => c (j t)) (x := fun t => t.2) a p

theorem bTrials (h : Control s c) :
    Suite s c (fun i => trials (arena (c i)) (palette (c i))) := by
  have g := ghostPixel h
  have b := bTest h (r := fun i => Paths.kill (arena (c i))) ⟨.kill,g,g⟩ two one
  exact b.node ((bAccepted h).append (bGuarded h))

end Matching.Adversary.Run.Print
