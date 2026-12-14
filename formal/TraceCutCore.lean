import TraceCutPaste

/-! Reduce a bounded simultaneous realization problem to sublists
which no two-way gate can split. Different sublists can use
different representatives. -/
namespace Matching.TraceCut

variable {Γ : Ctx} {i n : Nat} {ps : List (Trial Γ)} {f : Trial Γ → Spine → Prop}

def Works (i n : Nat) (ps : List (Trial Γ)) (f : Trial Γ → Spine → Prop) :=
  ∃ t : Tm Γ (.atom i), Fits n t ∧ ∀ p ∈ ps, f p (p.see t)

theorem separate (l : limit Γ i ≤ n) {g : Gate Γ i} {m : Trial Γ → Bool}
    (r : Fits (allowance (Pair Γ i)) g) (h : Tested ps g m)
    (x : Works i n (ps.filter m) f) (y : Works i n (ps.filter (fun p => !m p)) f) :
    Works i n ps f := by
  obtain ⟨a,s,u⟩ := x
  obtain ⟨b,t,v⟩ := y
  refine ⟨paste g a b,combine r l s t,?_⟩
  intro p z
  rw [choose (h p z)]
  cases e : m p with
  | true => exact u _ (List.mem_filter.mpr ⟨z,e⟩)
  | false => exact v _ (List.mem_filter.mpr ⟨z,by simp [e]⟩)

theorem shorter {p : Trial Γ} {m : Trial Γ → Bool} (w : p ∈ ps) (e : m p = false) :
    (ps.filter m).length < ps.length := by
  refine Nat.lt_of_le_of_ne (List.length_filter_le _ _) ?_
  intro h
  have q := List.length_filter_eq_length_iff.mp h p w
  simp [e] at q

theorem reduce {ps : List (Trial Γ)} (l : limit Γ i ≤ n)
    (h : ∀ qs, qs.Sublist ps → United i qs → Works i n qs f) : Works i n ps f := by
  by_cases u : United i ps
  · exact h ps (.refl _) u
  obtain ⟨g,m,e,w,r,⟨p,v,x⟩,⟨q,z,y⟩⟩ := bounded ps u
  have a := shorter z y
  have b := shorter (m := fun p => !m p) v (by simp [x])
  apply separate l (g := g) ⟨e,w⟩ r
  · exact reduce (ps := ps.filter m) l (fun qs s => h qs (s.trans List.filter_sublist))
  · exact reduce (ps := ps.filter (fun p => !m p)) l (fun qs s => h qs (s.trans List.filter_sublist))
termination_by ps.length

theorem sublists (l : limit Γ i ≤ n) :
    Works i n ps f ↔ ∀ qs, qs.Sublist ps → United i qs → Works i n qs f := by
  refine ⟨?_,reduce l⟩
  rintro ⟨t,h,q⟩ _ s _
  exact ⟨t,h,fun _ v => q _ (s.subset v)⟩

end Matching.TraceCut
