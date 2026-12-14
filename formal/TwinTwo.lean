import TwinObstruction

/-! For the actual scan programs even the last two active
assignments suffice to detect all changed indices. -/
namespace Matching.Twin

theorem zero_power : power .other (scan 0) = 2 := rfl
theorem one_power : power .count (scan 1) = 2 := rfl

theorem detects {t : Tm [] Choice.Want} {s : Test} {ts : Script}
    (p : power s t = 2) (m : t ∈ ts) : ¬ Conv (sub s.give (filled ts)) main := by
  intro e
  cases (forced (trial_forces e) t m).1.symm.trans p

theorem first_detected {ts : Script} (m : scan 0 ∈ ts) :
    ¬ Conv (sub Test.other.give (filled ts)) main := detects zero_power m

theorem last_detected {ts : Script} (m : scan 1 ∈ ts) :
    ¬ Conv (sub Test.count.give (filled ts)) main := detects one_power m

theorem both_rows {n : Nat} {bad : Test → List Nat} {f : Nat → Fin 2}
    (h : Across n (fun j => scan (f j)) bad) :
    n ≤ (bad .count).length + (bad .other).length := by
  have c : List.range n ⊆ bad .count ++ bad .other := by
    intro j a
    have k := List.mem_range.mp a
    have e : f j = 0 ∨ f j = 1 := by omega
    have m : scan (f j) ∈ change n j (scan (f j)) := List.mem_append_right _ List.mem_cons_self
    rcases e with r | r
    · have y : scan 0 ∈ change n j (scan (f j)) := by rw [← r]; exact m
      exact List.mem_append_right _ (Classical.byContradiction (fun d =>
        first_detected y (h _ k .other d)))
    · have y : scan 1 ∈ change n j (scan (f j)) := by rw [← r]; exact m
      exact List.mem_append_left _ (Classical.byContradiction (fun d =>
        last_detected y (h _ k .count d)))
  simpa only [List.length_range,List.length_append] using List.nodup_range.length_le_of_subset c

end Matching.Twin
