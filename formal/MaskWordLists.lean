import MaskWordGuard

/-! A common prefix or suffix of opposite permutations is empty.
Reversing just the order of blocks requires at least one block per letter. -/
namespace Matching.MaskWord

variable {I : Type} {n m : Nat}

theorem opposite {w x y s : List I} (h : w.Nodup) (p : 2 ≤ w.length)
    (u : s ++ x = w) (v : s ++ y = w.reverse) : s = [] := by
  subst w
  cases s with
  | nil => rfl
  | cons i s =>
    let t := s ++ x
    have d : i ∉ t := (List.nodup_cons.mp h).1
    have e : i :: (s ++ y) = t.reverse ++ [i] := v.trans List.reverse_cons
    have z : t.reverse ≠ [] := by
      intro b
      change 2 ≤ (i :: t).length at p
      rw [List.reverse_eq_nil_iff.mp b] at p
      simp at p
    cases g : t.reverse with
    | nil => exact (z g).elim
    | cons j l =>
      rw [g,List.cons_append] at e
      have r := (List.cons.inj e).1
      exact (d (List.mem_reverse.mp (by rw [g,r]; exact List.mem_cons_self))).elim

theorem palindrome {w : List I} (h : w.Nodup) (e : w.reverse = w) : w.length ≤ 1 := by
  by_cases u : 2 ≤ w.length
  · have z := opposite (s := w) h u (List.append_nil w) ((List.append_nil w).trans e.symm)
    simp [z]
  · omega

theorem short_blocks {L : List (List I)} (h : L.flatten.Nodup)
    (e : (L.map List.reverse).flatten = L.flatten) : L.flatten.length ≤ L.length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons l L ih =>
    rw [List.map_cons,List.flatten_cons,List.flatten_cons] at e
    obtain ⟨a,b⟩ := List.append_inj e (List.length_reverse (as := l))
    rw [List.flatten_cons] at h ⊢
    obtain ⟨hl,hL,_⟩ := List.nodup_append.mp h
    have u := palindrome hl a
    have v := ih hL b
    rw [List.length_append,List.length_cons]
    omega

theorem enough (pos : 2 ≤ n) (p : Split m n) : n ≤ m := by
  obtain ⟨s,t,L,len,e,v⟩ := p
  have h := List.nodup_finRange n
  have size : 2 ≤ (List.finRange n).length := by simpa using pos
  have u := opposite h size ((List.append_assoc _ _ _).symm.trans e)
    ((List.append_assoc _ _ _).symm.trans v)
  subst s
  rw [List.nil_append] at e v
  have r := congrArg List.reverse v
  have w := congrArg List.reverse e
  rw [List.reverse_append,List.reverse_reverse] at r
  rw [List.reverse_append] at w
  have z := List.reverse_eq_nil_iff.mp (opposite h size r w)
  subst t
  rw [List.append_nil] at e v
  have g : (L.map List.reverse).flatten = L.flatten := by
    have b := congrArg List.reverse v
    rw [List.reverse_flatten,List.map_reverse,List.reverse_reverse,List.reverse_reverse] at b
    exact b.trans e.symm
  have d := short_blocks (by rw [e]; exact h) g
  rwa [e,List.length_finRange,len] at d

end Matching.MaskWord
