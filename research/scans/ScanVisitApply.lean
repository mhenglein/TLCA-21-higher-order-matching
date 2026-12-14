import ScanVisitRows
import ScanPool

namespace Matching.Scan.Visit

open TraceCut (Trial params wrap supply trial Fits Sample Ordered Marked visits Tape Word
  quiet mute silent)
open Positive (Args Probe fill)
open TypedSpines (arrows)
open HOM (Inputs Query)
variable {L : Type} {ts : List GT} {Γ Δ : Ctx} {a b : Ty} {n : Nat}

abbrev Body (a : Ty) := Tm (params a []) (.atom a.result)

theorem lift_arg {g : List GT} {b : GT} (u : GTm [] b) (s : Sub (g.map mono) [])
    (ρ : GroundConversion.Ren [] g) : sub s (put (GroundConversion.ren u ρ)) = put u := by
  let r : Ren [] (g.map mono) := fun x => nomatch x
  erw [put_ren u ρ r (fun x => nomatch x),sub_ren,empty_unique (fun x => s (r x)) vars,sub_id]

theorem feed {g : List GT} (xs : Inputs ts) (v : GTm g (arrows ts)) (s : Sub (g.map mono) []) :
    nf (sub s (put (HOM.Surface.feed v xs))) = nf (fill (args xs) (sub s (put v))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [HOM.Surface.feed,ih]
    change nf (fill (args xs) (.app (sub s (put v))
      (sub s (put (GroundConversion.ren x (fun i => nomatch i)))))) = _
    rw [lift_arg]
    rfl

theorem input (r : HOM.Row ts) (t : Body (kind ts)) :
    nf (sub (push (wrap [] _ t) empty) (item r).input) =
      nf (sub (trial (probe r)).give t) := by
  have v := TraceCut.applied (args r.args) empty t
  have k : sub empty (wrap [] _ t) = wrap [] _ t := by rw [empty_unique empty vars,sub_id]
  rw [k] at v
  exact (feed (g := [arrows ts]) r.args (.var .z) (push (wrap [] _ t) empty)).trans v.same_nf

/-- The demands on the opened body. All arguments are closed. -/
def SolvesRows (m : HOM.Matching) (t : Body (kind m.parameters)) :=
  ∀ r ∈ m.equations, nf (sub (trial (probe r)).give t) = nf (item r).goal

theorem joint (m : HOM.Matching) (t : Body (kind m.parameters)) :
    SolvesRows m t ↔ Solves (compile m) (push (wrap [] _ t) empty) := by
  erw [rows (m.equations.map item)]
  constructor
  · intro h x y
    obtain ⟨r,g,rfl⟩ := List.mem_map.mp y
    exact conv_iff.mpr ((input r t).trans (h r g))
  · intro h r g
    exact (input r t).symm.trans (h _ (List.mem_map.mpr ⟨r,g,rfl⟩)).same_nf

theorem sample (m : HOM.Matching) (t : Body (kind m.parameters)) (h : SolvesRows m t) :
    Sample (frame (compile m).rhs) (kind m.parameters) t (trials m) := by
  constructor
  · have k := Pool.room (m.equations.map item)
    rw [List.length_map] at k
    rw [trials,List.length_map]
    exact k
  · intro x e
    obtain ⟨r,g,rfl⟩ := List.mem_map.mp e
    rw [h r g]
    exact ⟨Nat.zero_lt_succ _,Pool.entry _ _ (List.mem_map.mpr ⟨r,g,rfl⟩)⟩

end Matching.Scan.Visit
