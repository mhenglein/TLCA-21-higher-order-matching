import ScanVisit

namespace Matching.Scan.Visit

open TraceCut (Trial params wrap supply trial Fits Sample Ordered Marked visits Tape Word
  quiet mute silent)
open Positive (Args Probe fill)
open TypedSpines (arrows)
open HOM (Inputs Query)
variable {L : Type} {ts : List GT} {Γ Δ : Ctx} {a b : Ty} {n : Nat}

abbrev anchor (L : Type) : Query L := HOM.Base.shape false

/-- Only the outer call is constrained. The supplied state and four
fields may depend both on the state parameter and on the callback. -/
def Calls (t : GTm [] HOM.A) :=
  ∃ (d : GTm [HOM.C,HOM.D] HOM.D) (o v u r : GTm [HOM.C,HOM.D] HOM.U),
    t = .lam (.lam (.app (.app (.app (.app (.app (.var .z) d) o) v) u) r))

theorem common_alloc (t : GTm [] HOM.A) (h : Calls t) (j : L) :
    Before (mono HOM.A) (eval mute silent (put ((anchor L).alloc j)))
      (eval mute silent (put t)) := by
  obtain ⟨d,o,v,u,r,rfl⟩ := h
  intro _ y _ f g c
  let z : Assignment Word [mono HOM.C,mono HOM.D] := extend (a := mono HOM.C) g (extend (a := mono HOM.D) y (silent (Γ := [])))
  exact c _ (eval mute z (put d)) (least _ _) _ (eval mute z (put o)) (least _ _)
    _ (eval mute z (put v)) (least _ _) _ (eval mute z (put u)) (least _ _)
    _ (eval mute z (put r)) (least _ _)

theorem base_calls (q : Query L) (h : q ∈ HOM.Base.rows L) (j : L) :
    Calls (q.alloc j) := by
  simp only [HOM.Base.rows,HOM.channels,HOM.branches,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at h
  repeat' first | subst q; exact ⟨_,_,_,_,_,rfl⟩ | rcases h with h|h

theorem other_calls (a : HOM.Atom L) (j : L) : Calls (a.compile.alloc j) := by
  cases a with
  | ord g =>
    simp only [HOM.Atom.compile,HOM.Atom.ordRow]
    by_cases e : g j = true
    · erw [ite_eq_left e]; exact ⟨_,_,_,_,_,rfl⟩
    · erw [ite_eq_right e]; exact ⟨_,_,_,_,_,rfl⟩
  | _ => exact ⟨_,_,_,_,_,rfl⟩

end Matching.Scan.Visit
