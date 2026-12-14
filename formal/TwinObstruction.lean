import TwinScan

/-! Every replacement using only the children and independently
selecting gates fails, even when other sites are changed as well.
This is about retaining a family of enclosing calls. -/
namespace Matching.Twin

open Choice (Want useBoth ThroughGates)
open TraceCut (Ordered United)

def change (n j : Nat) (t : Tm [] Want) : Script :=
  List.replicate j useBoth ++ t :: List.replicate (n-(j+1)) useBoth

theorem length_change {n j : Nat} (p : j < n) (t : Tm [] Want) :
    (change n j t).length = n := by
  simp [change]; omega

theorem same_size (n : Nat) :
    Long (original (n+1)) ∧ Ground.expense (original (n+1)) = 5*(n+1) ∧
    Works (original (n+1)) ∧ Works (filled (List.replicate (n+1) useBoth)) := by
  obtain ⟨l,e⟩ := long_original (n+1)
  have h := solves n
  have v := same (n+1)
  exact ⟨l,e,h,(fun s => (v.subst s.give).trans (h.1 s)),(v.subst blackout).trans h.2⟩

theorem any_site {t : Tm [] Want} (h : ThroughGates t) {ts : Script} (p : t ∈ ts)
    (q : ∀ s : Test, Conv (sub s.give (filled ts)) main) : False :=
  necessary (all_exact (fun s => trial_forces (q s)) _ p) h

def Across (n : Nat) (u : Nat → Tm [] Want) (bad : Test → List Nat) :=
  ∀ j, j < n → ∀ s : Test, j ∉ bad s → Conv (sub s.give (filled (change n j (u j)))) main

theorem required {n : Nat} {bad : Test → List Nat} {u : Nat → Tm [] Want}
    (h : ∀ j < n, ThroughGates (u j)) (p : Across n u bad) :
    n ≤ (bad .order).length + (bad .count).length + (bad .other).length := by
  have c : List.range n ⊆ bad .order ++ bad .count ++ bad .other := by
    intro j r
    have k := List.mem_range.mp r
    apply Classical.byContradiction
    intro f
    refine any_site (ts := change n j (u j)) (h j k)
      (List.mem_append_right _ List.mem_cons_self) fun s => p j k s ?_
    intro m
    apply f
    cases s with
    | order => exact List.mem_append_left _ (List.mem_append_left _ m)
    | count => exact List.mem_append_left _ (List.mem_append_right _ m)
    | other => exact List.mem_append_right _ m
  simpa only [List.length_range,List.length_append] using List.nodup_range.length_le_of_subset c

theorem no_bound (b : Nat) (selectAt : Nat → Fin 2) :
    ¬ ∃ bad, Across (3*b+1) (fun j => scan (selectAt j)) bad ∧
      ∀ s, (bad s).length ≤ b := by
  rintro ⟨bad,h,k⟩
  have e := required (fun _ _ => scans _) h
  have x := k .order
  have y := k .count
  have z := k .other
  omega

theorem fixed :
    J.order = 4 ∧ group.length = 4 ∧ Ordered 0 group ∧ United 0 group ∧
    Ground.expense short = 0 ∧ Live.narrow 2 short = true ∧ Works short :=
  ⟨rfl,rfl,ordered,united,brief.2.1,rfl,brief.2.2⟩

end Matching.Twin
