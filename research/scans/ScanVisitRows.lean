import ScanVisitCalls

namespace Matching.Scan.Visit

open TraceCut (Trial params wrap supply trial Fits Sample Ordered Marked visits Tape Word
  quiet mute silent)
open Positive (Args Probe fill)
open TypedSpines (arrows)
open HOM (Inputs Query)
variable {L : Type} {ts : List GT} {Γ Δ : Ctx} {a b : Ty} {n : Nat}

abbrev kind (ts : List GT) := mono (arrows ts)

def args : {ts : List GT} → Inputs ts → Args [] (kind ts)
  | _, .nil => .stop
  | _, .cons u us => .more (put u) (args us)

def probe (r : HOM.Row ts) : Probe (kind ts) := ⟨[],args r.args⟩

def trials (m : HOM.Matching) : List (Trial (params (kind m.parameters) [])) :=
  m.equations.map fun r => trial (probe r)

def Precedes (σ τ : Sub Γ []) :=
  ∀ {b} (j : Var Γ b), Before b (eval mute silent (σ j)) (eval mute silent (τ j))

theorem add {σ τ : Sub Γ []} (e : Precedes σ τ) {v w : Tm [] a}
    (b : Before a (eval mute silent v) (eval mute silent w)) :
    Precedes (push v σ) (push w τ) := by
  intro _ i
  cases i with
  | vz => exact b
  | vs j => exact e j

theorem tail (q : Query L) (h : ∀ j, Calls (q.alloc j)) (ls : List L) (σ τ : Sub Γ [])
    (e : Precedes σ τ) :
    Precedes (supply (args ((anchor L).tailInputs ls)) σ) (supply (args (q.tailInputs ls)) τ) := by
  induction ls generalizing Γ with
  | nil => exact add e (least (mono HOM.R) _)
  | cons i ls ih => exact ih _ _ (add e (common_alloc _ (h i) i))

theorem first (ls : List L) (q : Query L) (h : ∀ j, Calls (q.alloc j)) :
    Common (trial (probe ((anchor L).row ls))) (trial (probe (q.row ls))) := by
  have z : Precedes (Γ := []) empty empty := fun j => nomatch j
  intro _ i
  exact tail q h ls (push (put (anchor L).root) empty) (push (put q.root) empty)
    (add z (least (mono HOM.D) _)) i

theorem all (ls : List L) (e : ls ≠ []) (as : List (HOM.Atom L)) :
    ∀ q ∈ trials (HOM.system ls e as), Common (trial (probe ((anchor L).row ls))) q := by
  intro q y
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp y
  change r ∈ (HOM.Base.rows L ++ as.map HOM.Atom.compile).map (fun q => q.row ls) at h
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp h
  apply first
  rcases List.mem_append.mp m with l|w
  · exact base_calls _ l
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp w
  exact other_calls a

end Matching.Scan.Visit
