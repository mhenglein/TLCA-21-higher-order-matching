import CallbackTree

/-! A payment for replacing an applied unary argument by a fresh
formal operator, including the case of no change in size. -/
namespace Matching.Callback

def distinct (l : List Nat) := l.eraseDups.length

theorem unique (l : List Nat) : l.eraseDups.Nodup := by
  suffices ∀ n (l : List Nat), l.length ≤ n → l.eraseDups.Nodup from this _ l (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro l h
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    subst l
    exact .nil
  | succ n ih =>
    intro l h
    cases l with
    | nil => exact .nil
    | cons a l =>
      rw [List.eraseDups_cons,List.nodup_cons]
      exact ⟨by simp,ih _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ h))⟩

theorem distinct_le (l : List Nat) : distinct l ≤ l.length :=
  (unique l).length_le_of_subset (fun _ h => List.mem_eraseDups.mp h)

theorem distinct_mono {l m : List Nat} (s : l ⊆ m) : distinct l ≤ distinct m :=
  (unique l).length_le_of_subset (fun _ h => List.mem_eraseDups.mpr (s (List.mem_eraseDups.mp h)))

theorem distinct_lt {l m : List Nat} (s : l ⊆ m) {x : Nat} (u : x ∉ l) (v : x ∈ m) :
    distinct l < distinct m := by
  have h : (x :: l.eraseDups).Nodup := List.nodup_cons.mpr ⟨fun i => u (List.mem_eraseDups.mp i),unique l⟩
  exact h.length_le_of_subset (List.cons_subset.mpr ⟨List.mem_eraseDups.mpr v,
    fun _ t => List.mem_eraseDups.mpr (s (List.mem_eraseDups.mp t))⟩)

theorem distinct_cons (x : Nat) (l : List Nat) : distinct (x :: l) ≤ distinct l + 1 := by
  have s : (x :: l).eraseDups ⊆ x :: l.eraseDups := by
    intro i h
    exact List.mem_cons.mpr ((List.mem_cons.mp (List.mem_eraseDups.mp h)).imp_right
      (fun e => List.mem_eraseDups.mpr e))
  exact (unique _).length_le_of_subset s

def ceiling (n : Nat) := n*n + n*n + n

namespace Shape

def rebate (t : Shape) := distinct t.labels + t.lit.toNat
def score (t : Shape) := ceiling t.size - t.rebate

variable {s t v : Shape}

theorem rebate_le (t : Shape) : t.rebate ≤ t.size :=
  Nat.le_trans (Nat.add_le_add_right (distinct_le t.labels) _) t.count

theorem score_low (t : Shape) : t.size*t.size + t.size*t.size ≤ t.score := by
  have := rebate_le t
  unfold score ceiling
  omega

theorem score_high (t : Shape) : t.score ≤ ceiling t.size := Nat.sub_le _ _

theorem below_next (s : Shape) {n : Nat} (p : s.size < n) : s.score < n*n + n*n := by
  have h := Nat.mul_le_mul p p
  rw [Nat.succ_mul,Nat.mul_succ] at h
  have l := score_high s
  unfold ceiling at l
  omega

theorem score_lt (p : s.size < t.size) : s.score < t.score :=
  Nat.lt_of_lt_of_le (below_next s p) (score_low t)

theorem score_le (h : s.size = t.size) (v : t.rebate ≤ s.rebate) : s.score ≤ t.score := by
  unfold score
  rw [h]
  exact Nat.sub_le_sub_left v _

theorem tie_lt (h : s.size = t.size) (v : t.rebate < s.rebate) : s.score < t.score := by
  have p := rebate_le s
  unfold score ceiling
  rw [h] at p ⊢
  omega

theorem score_zero (h : t.size = 0) : t.score = 0 := by simp [score,h,ceiling]

theorem split_positive (p : s.size + t.size ≤ v.size) (x : 0 < s.size) (y : 0 < t.size) :
    s.score + t.score < v.score := by
  have q := Nat.mul_le_mul p p
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add] at q
  have a := Nat.le_mul_of_pos_right s.size y
  have b := Nat.le_mul_of_pos_right t.size x
  have l := score_low v
  have m := score_high s
  have n := score_high t
  unfold ceiling at m n
  omega

theorem split_lt (p : s.size + t.size < v.size) : s.score + t.score < v.score := by
  by_cases x : s.size = 0
  · rw [score_zero x,Nat.zero_add]
    exact score_lt (by omega)
  by_cases y : t.size = 0
  · rw [score_zero y,Nat.add_zero]
    exact score_lt (by omega)
  exact split_positive (Nat.le_of_lt p) (by omega) (by omega)

theorem app_strict (b : Bool) (f x : Shape) :
    f.score + x.score < (app b f x).score := split_lt (Nat.lt_succ_self _)

end Shape
end Matching.Callback
