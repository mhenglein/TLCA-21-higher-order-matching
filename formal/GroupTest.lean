import GroupBind

/-! At a fixed leaf, a monotone three-row test on finitely many
ground holes is constant or selects one hole. -/
namespace Matching.Group

def Few (I : Type) := ∃ w : List I, ∀ i, i ∈ w

variable {I J Y X : Type} {P : Arena} {a : Ty}

theorem Few.sum (u : Few I) (v : Few J) : Few (I ⊕ J) := by
  obtain ⟨l,p⟩ := u
  obtain ⟨w,q⟩ := v
  refine ⟨l.map Sum.inl ++ w.map Sum.inr,?_⟩
  rintro (i|j)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨i,p i,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨j,q j,rfl⟩)

theorem adjacent (C : (I → Y) → Prop) {s t : I → Y} (y : C s) (n : ¬ C t)
    (l : List I) (z : ∀ j, j ∉ l → s j = t j) :
    ∃ i u v, C u ∧ ¬ C v ∧ ∀ j, j ≠ i → u j = v j := by
  classical
  induction l generalizing s with
  | nil => exact (n ((funext (fun j => z j (by simp)) : s = t) ▸ y)).elim
  | cons i l ih =>
    let m := fun j => if j = i then t i else s j
    by_cases h : C m
    · apply ih h
      intro j q
      by_cases e : j = i
      · simp [m,e]
      · exact (ite_eq_right e).trans (z j (by simp [e,q]))
    · exact ⟨i,s,m,y,h,fun j e => (ite_eq_right e).symm⟩

def Selects (r : Obs P) (C : Tape P I → Prop) :=
  (∀ s t, C s ↔ C t) ∨ ∃ i, ∀ s, C s ↔ Hit r (s i)

theorem select (r : Obs P) (C : Tape P I → Prop) (few : Few I)
    (mono : ∀ s t, (∀ j, Hit r (s j) → Hit r (t j)) → C s → C t)
    (tri : ∀ s t u, (∀ j, s j = t j ∨ s j = u j) → Neutral.Pick (C s) (C t) (C u)) :
    Selects r C := by
  classical
  by_cases k : ∃ s t, C s ∧ ¬ C t
  · obtain ⟨s,t,y,n⟩ := k
    obtain ⟨l,p⟩ := few
    obtain ⟨i,u,v,g,b,m⟩ := adjacent C y n l (fun j q => (q (p j)).elim)
    refine .inr ⟨i,fun w => ⟨?_,?_⟩⟩
    · intro a
      apply Classical.byContradiction
      intro no
      let x := fun j => if j = i then w i else u j
      have q : C x := by
        rcases tri x w u (by intro j; by_cases e : j = i <;> simp [x,e]) with z|z
        · exact z.mpr a
        · exact z.mpr g
      apply b
      apply mono x v _ q
      intro j
      by_cases e : j = i
      · simp [x,e,no]
      · simp [x,e,m j e]
    · intro a
      let x := fun j => if j = i then w i else v j
      have q : C x := by
        apply mono u x _ g
        intro j
        by_cases e : j = i
        · simp [x,e,a]
        · simp [x,e,m j e]
      rcases tri x w v (by intro j; by_cases e : j = i <;> simp [x,e]) with z|z
      · exact z.mp q
      · exact (b (z.mp q)).elim
  · have imp (s t : Tape P I) (a : C s) : C t :=
      Classical.byContradiction (fun b => k ⟨s,t,a,b⟩)
    exact .inl (fun s t => ⟨imp s t,imp t s⟩)

def Rising (f : (Y → Prop) → Prop) :=
  ∀ u v, (∀ y, u y → v y) → f u → f v

theorem stretch {f : (Y → Prop) → Prop} (p : Rising f) (s : Y → Prop) :
    f (fun _ => f s) ↔ f s := by
  refine ⟨fun g => ?_,fun e => p _ _ (fun _ _ => e) e⟩
  exact Classical.byContradiction (fun no => no (p _ s (fun _ e => (no e).elim) g))

theorem send {r : Obs P} {C : Tape P I → Prop} (pick : Selects r C)
    {f : (Y → Prop) → Prop} (p : Rising f) (s : Y → Tape P I) :
    f (fun y => C (s y)) ↔
      f (fun _ => C (fun j => light r (f (fun y => Hit r (s y j))))) := by
  rcases pick with z | ⟨i,q⟩
  · apply iff_of_eq
    apply congrArg f
    funext y
    exact propext (z _ _)
  · have e : (fun y => C (s y)) = (fun y => Hit r (s y i)) :=
      funext (fun y => propext (q _))
    rw [e]
    apply Iff.trans (stretch p _).symm
    apply iff_of_eq
    apply congrArg f
    funext _
    exact (propext ((q _).trans (lit r _))).symm

end Matching.Group
