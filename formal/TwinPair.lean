import TwinLane

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

theorem sibling : Pair R (last pushR) (last pushR) := by
  intro r s h
  have k : Block 0 (r lost) (s lost) := h _ _ (dim_pair A)
  exact ⟨fun e => k.1 (lane_head e),fun e => nomatch e⟩

/-- Both supplies of the original signal satisfy the relation.
In particular, a program may still use the signal directly. -/
theorem hosts : Pair Duo (signal true) (signal false) := by
  intro k k' h l l' g
  let F (x : Note) := l (fun _ => x)
  let c := l' (fun _ => k' id)
  have cut {x y : Note} (w : Block 0 x y) : ¬ Lane (F x) :=
    (show Block 0 (F x) (l' (fun _ => y)) from g _ _ (fun _ _ _ => w)).1
  have done (m : Pair D F (fun _ => c)) : Block 0 (k F) (k' (fun _ => c)) :=
    h _ _ m
  by_cases v : c = other
  · have first_step : Pair D F id := by
      intro x y p
      have p : Block 0 x y := p
      refine ⟨cut p,?_⟩
      intro e
      by_cases r : x = desired
      · exact p.2 r
      · have a : Block 0 x (k' id) := ⟨p.1,fun m => False.elim (r m)⟩
        have b : Block 0 (F x) c := g _ _ (fun _ _ _ => a)
        exact False.elim (b.2 e v)
    have z : Block 0 (k F) (k' id) := h _ _ first_step
    change Block 0 (k F) (k' (fun _ => c))
    by_cases r : k F = desired
    · apply done
      intro x y p
      have p : Block 0 x y := p
      have a : Block 0 x (k' id) := ⟨p.1,fun _ => z.2 r⟩
      exact g _ _ (fun _ _ _ => a)
    · exact ⟨z.1,fun e => False.elim (r e)⟩
  · exact done (fun _ _ p => ⟨cut p,fun _ => v⟩)

end Matching.Twin.GroundProbe
