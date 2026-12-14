import AdvProbeData

/-! A derived term with any fixed number of Church inputs has one
uniform class over all rows and all tuples of positive numerals. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape count power)
open Trace (Base)
open Arena (Data Language Row)
variable {R I J D : Type} {G : Gates R} {a b : Ty} {n d : Nat} {Γ Δ : Ctx}

theorem view_of_safe {v : R → Model (Box d)}
    (c : ∀ r, closed (Box d) (v r))
    (s : Safe G (I := Fin d) (Box d) (fun z _ => v z.1)) : View G v := by
  let u : Family R (Fin d) C := fun z _ => ValueAt v z.1 z.2
  have h : Safe G C u := safe_offer s (fun i z _ => count (z.2 i).val) input
  have a (r x) := closed_shape (closed_offer (c r) x)
  obtain ⟨j,k,p,f⟩ := ((h.app identity).app (endpoint 0)).good
  have b (r x) : cap (ValueAt v r x id (some 0)) = min (k (r,x)) 3 :=
    f (r,x) (fun _ => some 0)
  rcases p with m|⟨w,_,m⟩
  · right
    have t : Clear u := by
      intro z _
      rcases a z.1 z.2 with l|l
      · have e := b z.1 z.2
        unfold ValueAt at e
        erw [l,m] at e
        cases e
      · exact l
    rcases classify h t with q|⟨g,i,q⟩
    · exact Or.inl (fun r x => q (r,x) (fun _ => none))
    · exact Or.inr ⟨g,i,fun r x => q (r,x) (fun _ => none)⟩
  · left
    intro r x
    rcases a r x with l|⟨i,l⟩
    · exact l
    · have e := (b r x).trans (m (r,x))
      unfold ValueAt at e
      erw [l,id_count] at e
      have q := (w (r,x)).positive
      exact (Nat.ne_of_gt q e.symm).elim

theorem term_view {L : Language D} {H : Gates (Arena.Row D n)}
    (p : Basis L H) {v : Arena.Row D n → Model (Box d)} (q : Arena.Term L (Box d) v) :
    View H v := view_of_safe (term_closed p q) (safe_term p q)

end Matching.Adversary.Probe
