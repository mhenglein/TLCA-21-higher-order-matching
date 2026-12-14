import TraceCutCompose

/-! An equivalence class on a fixed finite list can itself be
identified by one gate total on the whole list. -/
namespace Matching.TraceCut

variable {Γ : Ctx} {i : Nat} {ps : List (Trial Γ)} {p q : Trial Γ}

def Together (i : Nat) (ps : List (Trial Γ)) (p q : Trial Γ) :=
  ∀ (g : Gate Γ i) m, Tested ps g m → m p = m q

theorem equivalence (i : Nat) (ps : List (Trial Γ)) : Equivalence (Together i ps) :=
  ⟨fun _ _ _ _ => rfl,fun h g m y => (h g m y).symm,
    fun x z g m y => (x g m y).trans (z g m y)⟩

theorem distinguish (v : ¬Together i ps p q) :
    ∃ g : Gate Γ i, ∃ m, Tested ps g m ∧ m p = true ∧ m q = false := by
  unfold Together at v
  obtain ⟨g,v⟩ := Classical.not_forall.mp v
  obtain ⟨m,v⟩ := Classical.not_forall.mp v
  have h : Tested ps g m := Classical.byContradiction fun w => v (fun t => False.elim (w t))
  have e : m p ≠ m q := fun a => v (fun _ => a)
  cases r : m p with
  | true => exact ⟨_,_,h,r,Bool.eq_false_iff.mpr fun a => e (r.trans a.symm)⟩
  | false =>
    have z : m q = true := by cases y : m q <;> first | rfl | exact False.elim (e (r.trans y.symm))
    have f := decide_branch (v := fun _ => false) (w := fun _ => true) h
      (fun _ _ _ => fixed_side _ _) (fun _ _ _ => fixed_side _ _)
    exact ⟨_,_,f,by rw [r]; rfl,by rw [z]; rfl⟩

theorem partition (p : Trial Γ) (qs : List (Trial Γ)) :
    ∃ g : Gate Γ i, ∃ m, Tested ps g m ∧ m p = true ∧
      ∀ q ∈ qs, ¬Together i ps p q → m q = false := by
  induction qs with
  | nil => exact ⟨fixedSide true,fun _ => true,fun _ _ => fixed_side _ _,rfl,by intro _ v; cases v⟩
  | cons q qs ih =>
    obtain ⟨g,m,h,z,r⟩ := ih
    by_cases e : Together i ps p q
    · refine ⟨g,m,h,z,?_⟩
      intro t v u
      rcases List.mem_cons.mp v with rfl | k
      · exact False.elim (u e)
      · exact r t k u
    obtain ⟨f,v,b,l,y⟩ := distinguish e
    have a := decide_branch (v := m) (w := fun _ => false) b
      (fun _ j _ => h _ j) (fun _ _ _ => fixed_side _ _)
    refine ⟨_,_,a,?_,?_⟩
    · simp [picked,l,z]
    intro t k u
    rcases List.mem_cons.mp k with rfl | w
    · simp [picked,y]
    · simp [picked,r t w u]

theorem isolate (i : Nat) (ps : List (Trial Γ)) (p : Trial Γ) :
    ∃ g : Gate Γ i, ∃ m, Tested ps g m ∧ m p = true ∧
      ∀ q ∈ ps, (m q = true ↔ Together i ps p q) := by
  obtain ⟨g,m,h,z,r⟩ := partition (i := i) (ps := ps) p ps
  refine ⟨g,m,h,z,?_⟩
  intro q b
  refine ⟨fun w => Classical.byContradiction fun k => ?_,fun k => (k g m h).symm.trans z⟩
  cases w.symm.trans (r q b k)

end Matching.TraceCut
