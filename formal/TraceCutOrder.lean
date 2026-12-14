import TraceCutCore

/-! A single shortest list of first visits. Remove later visits
to each mark. One trial then gives a prefix of every other
trial, including any that stop at a different rigid head. -/
namespace Matching.TraceCut

variable {Γ : Ctx} {i j : Nat} {ps : List (Trial Γ)} {t : Marked Γ i}
  {p : Trial Γ} {S : Nat → Bool}

def Hits (ps : List (Trial Γ)) (t : Marked Γ i) (S : Nat → Bool) :=
  ∀ p ∈ ps, ∃ k, (visits p t).find? S = some k

theorem unanimous (h : United i ps) (v : Hits ps t S)
    (u : p ∈ ps) (q : (visits p t).find? S = some j) :
    ∀ r ∈ ps, (visits r t).find? S = some j := by
  let m := fun r => (visits r t).find? S == some j
  have test : Tested ps (gate t S j) m := by
    intro r a
    obtain ⟨k,e⟩ := v r a
    rw [show m r = (k == j) by simp [m,e]]
    exact takes _ e
  intro r a
  by_cases b : m r = true
  · exact eq_of_beq b
  exact False.elim (h _ m test ⟨⟨p,u,by simp [m,q]⟩,r,a,Bool.eq_false_iff.mpr b⟩)

theorem common (h : United i ps) (v : ps ≠ []) (t : Marked Γ i) :
    ∃ p ∈ ps, ∀ j ∈ visits p t, ∀ r ∈ ps, j ∈ visits r t := by
  let S := fun k => !(ps.all (fun p => decide (k ∈ visits p t)))
  have witness : ∃ p ∈ ps, (visits p t).find? S = none := by
    apply Classical.byContradiction
    intro u
    have every : Hits ps t S := by
      intro r a
      cases e : (visits r t).find? S with
      | none => exact False.elim (u ⟨r,a,e⟩)
      | some => exact ⟨_,rfl⟩
    obtain ⟨p,a⟩ := List.exists_mem_of_ne_nil _ v
    obtain ⟨k,e⟩ := every p a
    have alt := List.find?_some e
    have all : ps.all (fun p => decide (k ∈ visits p t)) = true :=
      List.all_eq_true.mpr fun r b =>
        decide_eq_true (List.mem_of_find?_eq_some (unanimous h every a e r b))
    simp [S,all] at alt
  obtain ⟨p,a,e⟩ := witness
  refine ⟨p,a,?_⟩
  intro k c r b
  have y := List.find?_eq_none.mp e k c
  unfold S at y
  have z : ps.all (fun p => decide (k ∈ visits p t)) = true := by
    simpa using y
  exact of_decide_eq_true (List.all_eq_true.mp z r b)

theorem earliest (h : United i ps) (v : ps ≠ []) (t : Marked Γ i) :
    ∃ p ∈ ps, ∀ r ∈ ps, Earlier (visits p t) (visits r t) := by
  obtain ⟨p,a,b⟩ := common h v t
  refine ⟨p,a,?_⟩
  intro r m S j e
  refine unanimous h ?_ a e r m
  intro q g
  cases z : (visits q t).find? S with
  | some => exact ⟨_,rfl⟩
  | none =>
    have l := b j (List.mem_of_find?_eq_some e) q g
    exact False.elim (List.find?_eq_none.mp z j l (List.find?_some e))

def Ordered (i : Nat) (ps : List (Trial Γ)) :=
  ps ≠ [] → ∀ t : Marked Γ i, ∃ p ∈ ps,
    ∀ r ∈ ps, (visits p t).eraseDups <+: (visits r t).eraseDups

theorem ordered (h : United i ps) : Ordered i ps := by
  intro v t
  obtain ⟨p,a,b⟩ := earliest h v t
  exact ⟨p,a,fun r m => initial _ _ (b r m)⟩

end Matching.TraceCut
