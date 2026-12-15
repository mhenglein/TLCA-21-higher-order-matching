import CallbackFit

namespace Matching.Callback.Shape

variable {t v s : Shape} {k n : Nat}

/-- Evaluate every use of the formal operator at the unary context v. -/
def act (k n : Nat) (v : Shape) := run k (fun u => plug n u v)

def Proper (k : Nat) (v : Shape) := k ∈ v.holes ∧ 0 < v.size

theorem act_size (p : Proper n v) (t : Shape) : t.size ≤ (act k n v t).size := by
  induction t with
  | name | hole => exact Nat.zero_le _
  | lam _ ih => exact ih
  | app _ _ _ ih iu => exact Nat.succ_le_succ (Nat.add_le_add ih iu)
  | mark i t ih =>
    change t.size + 1 ≤ (if i = k then plug n (act k n v t) v else mark i (act k n v t)).size
    split
    · have := plug_live p.1 (act k n v t)
      have := p.2
      omega
    · exact Nat.succ_le_succ ih

theorem act_live (p : Proper n v) (h : k ∈ t.labels) :
    t.size + v.size ≤ (act k n v t).size + 1 := by
  induction t with
  | name | hole => cases h
  | lam _ ih => exact ih h
  | app b f u ih iu =>
    have := act_size (k := k) p f
    have := act_size (k := k) p u
    change f.size + u.size + 1 + v.size ≤ (act k n v f).size + (act k n v u).size + 1 + 1
    rcases List.mem_append.mp h with m | m
    · have := ih m; omega
    · have := iu m; omega
  | mark i t ih =>
    change t.size + 1 + v.size ≤
      (if i = k then plug n (act k n v t) v else mark i (act k n v t)).size + 1
    split
    · have := plug_live p.1 (act k n v t)
      have := act_size (k := k) p t
      omega
    · next e =>
      have := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
      rw [size]; omega

theorem act_marks (k n : Nat) (v t : Shape) :
    (∀ i ∈ (act k n v t).labels, (i ∈ t.labels ∧ i ≠ k) ∨ i ∈ v.labels) ∧
    ((act k n v t).lit = true → t.lit = true ∨ v.lit = true) := by
  induction t with
  | name | hole => exact ⟨(by intro _ h; cases h),by intro h; cases h⟩
  | lam _ ih => exact ih
  | app b f t ih iu =>
    constructor
    · intro i m
      rcases List.mem_append.mp m with h | h
      · exact (ih.1 i h).imp_left fun z => ⟨List.mem_append_left _ z.1,z.2⟩
      · exact (iu.1 i h).imp_left fun z => ⟨List.mem_append_right _ z.1,z.2⟩
    · change (b || (act k n v f).lit || (act k n v t).lit) = true →
        (b || f.lit || t.lit) = true ∨ v.lit = true
      simp only [Bool.or_eq_true]
      rintro ((z | z) | z)
      · exact .inl (.inl (.inl z))
      · exact (ih.2 z).imp_left (fun h => .inl (.inr h))
      · exact (iu.2 z).imp_left .inr
  | mark j u ih =>
    have aux (i : Nat) (m : i ∈ (act k n v u).labels) :
        (i ∈ (mark j u).labels ∧ i ≠ k) ∨ i ∈ v.labels :=
      (ih.1 i m).imp_left fun z => ⟨List.mem_cons_of_mem _ z.1,z.2⟩
    by_cases e : j = k
    · have h : act k n v (mark j u) = plug n (act k n v u) v := ite_eq_left e
      rw [h]
      obtain ⟨l,b⟩ := plug_labels n (act k n v u) v
      constructor
      · intro i m
        exact (List.mem_append.mp (l m)).elim Or.inr (aux i)
      · exact fun z => (b z).elim Or.inr ih.2
    · have h : act k n v (mark j u) = mark j (act k n v u) := ite_eq_right e
      rw [h]
      refine ⟨?_,ih.2⟩
      intro i m
      rcases List.mem_cons.mp m with rfl | z
      · exact Or.inl ⟨List.mem_cons_self,e⟩
      · exact aux i z

theorem distinct_append (x y : List Nat) : distinct (x ++ y) ≤ distinct y + x.length := by
  induction x with
  | nil => simp
  | cons i x ih =>
    rw [List.cons_append,List.length_cons]
    exact Nat.le_trans (distinct_cons _ _) (Nat.succ_le_succ ih)

theorem act_rebate (h : k ∈ t.labels) (v : Shape) :
    (act k n v t).rebate + 1 ≤ t.rebate + v.size := by
  let l := t.labels.filter fun i => decide (i ≠ k)
  have a : distinct l < distinct t.labels :=
    distinct_lt (fun _ m => (List.mem_filter.mp m).1) (by simp [l]) h
  obtain ⟨f,w⟩ := act_marks k n v t
  have b : (act k n v t).labels ⊆ v.labels ++ l := by
    intro i m
    exact List.mem_append.mpr ((f i m).elim
      (fun ⟨u,z⟩ => Or.inr (List.mem_filter.mpr ⟨u,decide_eq_true z⟩)) Or.inl)
  have d := Nat.le_trans (distinct_mono b) (distinct_append _ _)
  have e : (act k n v t).lit.toNat ≤ t.lit.toNat + v.lit.toNat := by
    cases u : (act k n v t).lit
    · exact Nat.zero_le _
    · rcases w u with z | z
      · rw [z]; exact Nat.le_add_right _ _
      · rw [z]; exact Nat.le_add_left _ _
  have := v.count
  unfold rebate
  omega

theorem act_score (p : Proper n v) (t : Shape) : t.score ≤ (act k n v t).score := by
  by_cases h : k ∈ t.labels
  · rcases Nat.eq_or_lt_of_le (act_size (k := k) p t) with e | e
    · exact score_le e (by have := act_live p h; have := act_rebate (n := n) h v; omega)
    · exact Nat.le_of_lt (score_lt e)
  · rw [act,run_absent h]; exact Nat.le_refl _

theorem act_strict (p : Proper n v) (h : k ∈ t.labels) (off : v.lit = false)
    (old : v.labels ⊆ t.labels) (fresh : k ∉ v.labels) :
    t.score < (act k n v t).score := by
  rcases Nat.eq_or_lt_of_le (act_size (k := k) p t) with e | e
  · have m := act_marks k n v t
    have sub : (act k n v t).labels ⊆ t.labels :=
      fun i u => (m.1 i u).elim And.left (fun v => old v)
    have lost : k ∉ (act k n v t).labels :=
      fun u => (m.1 k u).elim (fun z => z.2 rfl) fresh
    have d := distinct_lt sub lost h
    have l : (act k n v t).lit.toNat ≤ t.lit.toNat := by
      cases u : (act k n v t).lit
      · exact Nat.zero_le _
      · rw [(m.2 u).resolve_right (by simp [off])]; exact Nat.le_refl _
    exact tie_lt e (Nat.add_lt_add_of_lt_of_le d l)
  · exact score_lt e

end Matching.Callback.Shape
