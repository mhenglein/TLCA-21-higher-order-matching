import AdvUndecidable
import AdvPackTarget

/-! # The fixed-target printer and machine theorem -/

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

/-! A literal fixed target of order three for the independent proof. -/
namespace Matching.Adversary.Run.Packed

open Source Arena.Code
open Tape (Machine Stops DecidesAt)

theorem print_matching : Words controllerCode (fun c => output (Pack.fixed c.machine)) :=
  @outputProgram Controller controllerCode (fun c => Pack.fixed c.machine)
    (@Print.bPackedInstance Controller controllerCode (fun c => c) (Builds.input controllerCode))

def matchingCompiler : Compiler output Pack.Restricted Solvable where
  build c := Pack.fixed c.machine
  printer := print_matching
  promise _ := Pack.fixed_shape _
  correct _ := Pack.fixed_reduction _

def pureCompiler : Compiler output Pack.Restricted PureSolvable where
  build := matchingCompiler.build
  printer := matchingCompiler.printer
  promise := matchingCompiler.promise
  correct c := Pack.pure_fixed c.machine

theorem reduction (M : Machine) :
    ∃ F : Bits → Problem, Words (cells truth) (fun w => output (F w)) ∧
      ∀ w, Pack.Restricted (F w) ∧ (Stops M w true ↔ Solvable (F w)) :=
  matchingCompiler.reduction M

theorem diagonal (M : Machine) :
    ∃ P, Pack.Restricted P ∧ (Stops M (output P) false ↔ Solvable P) :=
  matchingCompiler.self M false

theorem undecidable (M : Machine) :
    ¬ ∀ P, Pack.Restricted P → DecidesAt M (output P) (Solvable P) :=
  matchingCompiler.undecidable M

theorem pure_undecidable (M : Machine) :
    ¬ ∀ P, Pack.Restricted P → DecidesAt M (output P) (PureSolvable P) :=
  pureCompiler.undecidable M

theorem open_undecidable (M : Machine) :
    ¬ ∀ P, Pack.Restricted P → DecidesAt M (output P) (OpenSolvable P) := by
  intro h
  apply undecidable M
  intro P k
  rw [← Matching.open_iff]
  exact h P k

theorem negative_unrecognizable (M : Machine) :
    ¬ ∀ P, Pack.Restricted P → (Stops M (output P) true ↔ ¬ Solvable P) :=
  matchingCompiler.negative_unrecognizable M

end Matching.Adversary.Run.Packed
