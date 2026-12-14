import TwinAccess

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

variable {t : Tm [] Want} {ts : Script}

theorem at_site (v : Through t) (p : t ∈ ts)
    (q : ∀ s : Test, Conv (sub s.give (filled ts)) main) : False :=
  cannot (all_exact (fun s => trial_forces (q s)) _ p) v

theorem required {n : Nat} {bad : Test → List Nat} {u : Nat → Tm [] Want}
    (h : ∀ j < n, Through (u j)) (p : Across n u bad) :
    n ≤ (bad .order).length + (bad .count).length + (bad .other).length := by
  have c : List.range n ⊆ bad .order ++ bad .count ++ bad .other := by
    intro j r
    have k := List.mem_range.mp r
    apply Classical.byContradiction
    intro f
    refine at_site (ts := change n j (u j)) (h j k)
      (List.mem_append_right _ List.mem_cons_self) fun s => p j k s ?_
    intro m
    apply f
    cases s with
    | order => exact List.mem_append_left _ (List.mem_append_left _ m)
    | count => exact List.mem_append_left _ (List.mem_append_right _ m)
    | other => exact List.mem_append_right _ m
  simpa only [List.length_range,List.length_append] using List.nodup_range.length_le_of_subset c

theorem no_budget (b : Nat) (u : Nat → Tm [] Want) (h : ∀ j < 3*b+1, Through (u j)) :
    ¬ ∃ bad, Across (3*b+1) u bad ∧ ∀ s, (bad s).length ≤ b := by
  rintro ⟨bad,p,q⟩
  have := required h p
  have := q .order
  have := q .count
  have := q .other
  omega

end Matching.Twin.GroundProbe
