import CallbackScore

namespace Matching.Callback.Shape

variable {s t u : Shape} {k : Nat}

theorem no_marks (p : t.size = 0) : t.labels = [] ∧ t.lit = false := by
  have h := t.count
  rw [p] at h
  cases e : t.lit <;> simp [e] at h ⊢
  exact h

theorem plug_size (k : Nat) (x t : Shape) : t.size ≤ (plug k x t).size := by
  induction t with
  | name | hole => exact Nat.zero_le _
  | lam _ ih => exact ih
  | app _ _ _ ih iu => exact Nat.succ_le_succ (Nat.add_le_add ih iu)
  | mark _ _ ih => exact Nat.succ_le_succ ih

theorem plug_live (h : k ∈ t.holes) (x : Shape) : t.size + x.size ≤ (plug k x t).size := by
  induction t with
  | name => cases h
  | hole j =>
    obtain rfl := List.mem_singleton.mp h
    simp [plug,size]
  | lam _ ih => exact ih h
  | mark _ _ ih =>
    simp only [plug,size]
    have := ih h
    omega
  | app _ f t ih iu =>
    have := plug_size k x f
    have := plug_size k x t
    simp only [plug,size]
    rcases List.mem_append.mp h with v | v
    · have := ih v; omega
    · have := iu v; omega

theorem plug_labels (k : Nat) (x t : Shape) :
    (plug k x t).labels ⊆ t.labels ++ x.labels ∧
    ((plug k x t).lit = true → t.lit = true ∨ x.lit = true) := by
  induction t with
  | name => exact ⟨by simp [plug,labels],by simp [plug,lit]⟩
  | hole i => by_cases h : i = k <;> simp [plug,h,labels,lit]
  | lam _ ih => exact ih
  | mark i t ih =>
    refine ⟨?_,ih.2⟩
    intro j m
    rcases List.mem_cons.mp m with rfl | m
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append.mpr ((List.mem_append.mp (ih.1 m)).imp_left (List.mem_cons_of_mem _))
  | app _ _ _ ih iu =>
    constructor
    · intro j m
      rcases List.mem_append.mp m with m | m
      · exact List.mem_append.mpr ((List.mem_append.mp (ih.1 m)).imp_left (List.mem_append_left _))
      · exact List.mem_append.mpr ((List.mem_append.mp (iu.1 m)).imp_left (List.mem_append_right _))
    · simp only [plug,lit,Bool.or_eq_true]
      rintro ((v | v) | v)
      · exact .inl (.inl (.inl v))
      · exact (ih.2 v).imp_left (fun h => .inl (.inr h))
      · exact (iu.2 v).imp_left .inr

theorem plug_tie (k : Nat) (h : s.size = 0) (t : Shape) :
    (plug k s t).size = t.size ∧ (plug k s t).labels = t.labels ∧ (plug k s t).lit = t.lit := by
  obtain ⟨l,r⟩ := no_marks h
  induction t with
  | name => exact ⟨rfl,rfl,rfl⟩
  | hole i => by_cases e : i = k <;> simp [plug,e,labels,size,lit,l,r,h]
  | lam _ ih => exact ih
  | mark _ _ ih => simp [plug,size,labels,lit,ih]
  | app _ _ _ ih iu => simp [plug,size,labels,lit,ih,iu]

theorem plug_score (k : Nat) (s t : Shape) : t.score ≤ (plug k s t).score := by
  by_cases h : k ∈ t.holes
  · by_cases x : s.size = 0
    · obtain ⟨e,l,r⟩ := plug_tie k x t
      exact score_le e.symm (by simp [rebate,l,r])
    · exact Nat.le_of_lt (score_lt (by have := plug_live h s; omega))
  · rw [plug_absent h]; exact Nat.le_refl _

def Ground (t : Shape) := t = .name ∨ (∃ i, t = .hole i) ∨ 0 < t.size

theorem identity (g : t.Ground) (h : k ∈ t.holes) (z : t.size = 0) : t = .hole k := by
  rcases g with rfl | ⟨i,rfl⟩ | p
  · cases h
  · rw [List.mem_singleton.mp h]
  · omega

theorem plug_sum (g : t.Ground) (h : k ∈ t.holes) (s : Shape) :
    t.score + s.score ≤ (plug k s t).score := by
  by_cases e : t.size = 0
  · rw [score_zero e,identity g h e,plug,ite_eq_left rfl,Nat.zero_add]
    exact Nat.le_refl _
  by_cases v : s.size = 0
  · rw [score_zero v,Nat.add_zero]
    exact plug_score k _ _
  exact Nat.le_of_lt (split_positive (plug_live h s) (by omega) (by omega))

end Matching.Callback.Shape
