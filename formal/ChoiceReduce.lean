import ChoiceHoles

/-! If a child does not suffice in place of the whole template,
the exact residual tests on that child are strictly cheaper.
We also cover absent children and arbitrary ground result atoms. -/
namespace Matching.Choice

variable {A B : Ty} {l : List (Job A B)}

theorem one_bad (w : Well l) {j : Job A B} (m : j ∈ l) (h : ¬j.Picks) :
    ∃ rs, Cheaper l rs := by
  obtain ⟨u,k⟩ := w j m
  rcases (Job.three u k).resolve_left h with z | z
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem m
    exact ⟨_,ignore_one j z a b⟩
  · have g : Ground j.test := by
      obtain ⟨i,e,_⟩ := k.1
      exact ⟨i,e⟩
    exact ⟨_,all_open _,smaller (List.mem_map_of_mem m) g z,equivalent _⟩

theorem reduce (w : Well l) :
    (∀ j ∈ l, j.Picks) ∨ ∃ rs, Cheaper l rs := by
  by_cases h : ∀ j ∈ l, j.Picks
  · exact .inl h
  · obtain ⟨j,k⟩ := Classical.not_forall.mp h
    have m : j ∈ l := Classical.byContradiction fun v => k (fun e => False.elim (v e))
    exact .inr (one_bad w m (fun p => k (fun _ => p)))

theorem smaller_list (w : Well l) {j : Job A B} (m : j ∈ l)
    {x : Obj B} (f : j.row.read (j.child x) ≠ j.test.read x) :
    ∃ rs, Ready rs ∧ rs.length < cost x (tests l) ∧
      cost x rs < cost x (tests l) ∧
      ∀ y, Same x y rs ↔ ∀ j ∈ l, j.row.read (j.fill.act x) = j.row.read (j.fill.act y) := by
  have v : ¬j.Picks := by
    intro p
    apply f
    rw [Job.test,Row.after,p x]
  obtain ⟨rs,u,k,z⟩ := one_bad w m v
  refine ⟨rs,u,Nat.lt_of_le_of_lt (price rs x) (k x),k x,?_⟩
  intro y
  rw [z]
  simp [Same,tests,Job.test,Row.after]

end Matching.Choice
