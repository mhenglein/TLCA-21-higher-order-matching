import TraceCutIsolate

/-! The maximal ordered groups do not depend on the demanded
results. One representative per group suffices at the same
live width. A proper subset of a group need not be ordered. -/
namespace Matching.TraceCut

variable {Γ : Ctx} {i n : Nat} {ps qs : List (Trial Γ)} {p q : Trial Γ}

noncomputable def group (i : Nat) (ps : List (Trial Γ)) (p : Trial Γ) := by
  classical
  exact ps.filter (fun q => decide (Together i ps p q))

theorem member : q ∈ group i ps p ↔ q ∈ ps ∧ Together i ps p q := by
  classical
  simp [group]

theorem inside (u : United i qs) (v : qs ⊆ ps) (k : p ∈ qs) : qs ⊆ group i ps p := by
  intro q y
  refine member.mpr ⟨v y,?_⟩
  intro g m h
  have d := u g m fun _ w => h _ (v w)
  cases b : m p <;> cases c : m q
  · rfl
  · exact False.elim (d ⟨⟨q,y,c⟩,p,k,b⟩)
  · exact False.elim (d ⟨⟨p,k,b⟩,q,y,c⟩)
  · rfl

theorem grouped (i : Nat) (ps : List (Trial Γ)) (p : Trial Γ) : United i (group i ps p) := by
  rintro g m y ⟨⟨q,u,b⟩,r,w,c⟩
  obtain ⟨z,t⟩ := member.mp u
  obtain ⟨l,k⟩ := member.mp w
  obtain ⟨a,v,h,_,eq⟩ := isolate i ps p
  have left (j) (s : j ∈ ps) (x : v j = true) : Takes g j (m j) :=
    y j (member.mpr ⟨s,(eq j s).mp x⟩)
  have yes := decide_branch (v := m) (w := fun _ => false) h left
    (fun _ _ _ => fixed_side _ _)
  have bad := (t _ _ yes).symm.trans (k _ _ yes)
  simp [picked,(eq _ z).mpr t,(eq _ l).mpr k,b,c] at bad

theorem groups (l : limit Γ i ≤ n) (f : Trial Γ → Spine → Prop) :
    Works i n ps f ↔ ∀ p ∈ ps, Works i n (group i ps p) f := by
  constructor
  · rintro ⟨t,e,h⟩ p _
    exact ⟨t,e,fun _ q => h _ (member.mp q).1⟩
  intro y
  apply reduce l
  intro qs s u
  by_cases e : qs = []
  · subst qs
    exact ⟨.con 0,⟨.base (.con _),rfl⟩,by intro _ m; cases m⟩
  obtain ⟨p,k⟩ := List.exists_mem_of_ne_nil _ e
  obtain ⟨t,w,m⟩ := y _ (s.subset k)
  exact ⟨t,w,fun _ r => m _ (inside u s.subset k r)⟩

end Matching.TraceCut
