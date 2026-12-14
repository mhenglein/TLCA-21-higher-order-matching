import AdvSwitchTable

/-! A finite choice argument. If the decision for one colour depends
only on which positions have that colour, and each constant input
chooses its own colour, the same position decides every input. -/
namespace Matching.Adversary.Colours

abbrev Hue := Fin 3
abbrev Pattern (n : Nat) := Fin n → Hue

variable {n : Nat} {f : Pattern n → Hue}

structure Law (f : Pattern n → Hue) : Prop where
  agrees : ∀ c, f (fun _ => c) = c
  depends : ∀ u v c, f u = c → (∀ i, u i = c ↔ v i = c) → f v = c

def seen (f : Pattern n → Hue) (u : Pattern n) (i : Fin n) := u i = f u

theorem Law.in_range (h : Law f) (u : Pattern n) : ∃ i, seen f u i := by
  apply Classical.byContradiction
  intro e
  have other : ∀ i : Hue, ∃ j, j ≠ i := by decide
  obtain ⟨b,k⟩ := other (f u)
  have a := h.depends u (fun _ => b) (f u) rfl (fun i =>
    ⟨fun p => (e ⟨i,p⟩).elim,fun p => (k p).elim⟩)
  exact k ((h.agrees _).symm.trans a)

theorem Law.different (h : Law f) (u v : Pattern n) (ne : f u ≠ f v) :
    ∃ i, seen f u i ∧ seen f v i := by
  apply Classical.byContradiction
  intro e
  have other : ∀ i j : Hue, ∃ k, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨b,p,q⟩ := other (f u) (f v)
  let w : Pattern n := fun i => if u i = f u then f u else if v i = f v then f v else b
  have x := h.depends u w (f u) rfl (by
    intro i
    unfold w
    by_cases k : u i = f u
    · simp [k]
    · rw [if_neg k]; split
      · exact iff_of_false k ne.symm
      · exact iff_of_false k p)
  have y := h.depends v w (f v) rfl (by
    intro i
    unfold w
    by_cases k : u i = f u
    · have l : v i ≠ f v := fun r => e ⟨i,k,r⟩
      simp [k,l,ne]
    · simp [k,q])
  exact ne (x.symm.trans y)

theorem Law.intersect (h : Law f) (u v : Pattern n) :
    ∃ i, seen f u i ∧ seen f v i := by
  by_cases p : f u = f v
  · have other : ∀ i : Hue, ∃ j k, j ≠ k ∧ j ≠ i ∧ k ≠ i := by decide
    obtain ⟨j,k,d,a,b⟩ := other (f u)
    let w : Pattern n := fun i => if u i = f u then j else k
    have e : f w ≠ f u := by
      obtain ⟨i,r⟩ := h.in_range w
      rw [← show w i = f w from r]
      unfold w
      split
      · exact a
      · exact b
    obtain ⟨i,l,r⟩ := h.different u w e.symm
    have t : f w = j := by
      rw [← show w i = f w from r]
      exact if_pos l
    obtain ⟨m,x,y⟩ := h.different v w (p ▸ e.symm)
    exact ⟨m,by
      by_cases u' : u m = f u
      · exact u'
      · exact (d (t.symm.trans ((show w m = f w from y).symm.trans (if_neg u')))).elim,x⟩
  · exact h.different u v p

theorem Law.refine (h : Law f) (u v : Pattern n) :
    ∃ w, ∀ i, seen f w i → seen f u i ∧ seen f v i := by
  let w : Pattern n := fun i =>
    if u i = f u then (if v i = f v then 0 else 1) else 2
  obtain ⟨i,x,y⟩ := h.intersect u w
  obtain ⟨j,r,t⟩ := h.intersect v w
  have a : f w ≠ 2 := by
    rw [← show w i = f w from y]
    unfold w
    rw [if_pos (show u i = f u from x)]
    split <;> decide
  have b : f w ≠ 1 := by
    rw [← show w j = f w from t]
    unfold w
    rw [if_pos (show v j = f v from r)]
    split <;> decide
  refine ⟨w,fun k p => ?_⟩
  change w k = f w at p
  unfold w at p
  split at p
  · next i =>
    split at p
    · next j => exact ⟨i,j⟩
    · exact (b p.symm).elim
  · exact (a p.symm).elim

theorem position (h : Law f) : ∃ i, ∀ u, f u = u i := by
  apply Classical.byContradiction
  intro bad
  have hide (xs : List (Fin n)) : ∃ u, ∀ i ∈ xs, ¬ seen f u i := by
    induction xs with
    | nil => exact ⟨fun _ => 0,fun _ k => nomatch k⟩
    | cons i xs ih =>
      obtain ⟨u,p⟩ := ih
      obtain ⟨v,q⟩ := Classical.not_forall.mp (show ¬ ∀ u, f u = u i from fun r => bad ⟨i,r⟩)
      obtain ⟨w,r⟩ := h.refine u v
      refine ⟨w,fun j k t => ?_⟩
      rcases List.mem_cons.mp k with k|k
      · subst j
        exact q (Eq.symm (r _ t).2)
      · exact p _ k (r _ t).1
  obtain ⟨u,p⟩ := hide (List.finRange n)
  obtain ⟨i,k⟩ := h.in_range u
  exact p i (List.mem_finRange _) k

end Matching.Adversary.Colours
