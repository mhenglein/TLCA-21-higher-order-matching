import CallbackCompress

namespace Matching.Callback

variable {d i : Nat} {q : Query} {t : Shape} {f : Unary}

theorem Shape.one_copy (p : d ∈ t.labels) (le : t.size ≤ 1)
    (z : (Shape.run d id t).size = 0) (g : (Shape.run d id t).Ground) :
    ∃ u, t = .mark d u ∧ u.labels = [] := by
  cases t with
  | name | hole => cases p
  | lam t =>
    rcases g with e | ⟨_,e⟩ | e
    · cases e
    · cases e
    · omega
  | app _ _ _ => simp [Shape.run,Shape.size] at z
  | mark j t =>
    rw [Shape.size] at le
    have u := (Shape.no_marks (t := t) (by omega)).1
    simp only [Shape.labels,u,List.mem_singleton] at p
    subst j
    exact ⟨_,rfl,u⟩

theorem once (h : Real (K i) d q) (l : Live d (context q))
    (le : (trace d q).size ≤ 1) (z : (line q).1.size = 0) (f : Unary) :
    ask q f = run f (line q) := by
  have g : (line q).1.Ground := (h.apply (real_id _ _)).cell.2
  have e : (line q).1 = Shape.run d id (trace d q) := ask_at h (Nat.le_refl _) _
  rw [e] at z g
  obtain ⟨u,a,b⟩ := Shape.one_copy (named h l) le z g
  refine Prod.ext ?_ ?_
  · change _ = f.1 (line q).1
    have v : d ∉ u.labels := by simp [b]
    rw [ask_at h (Nat.le_refl _),e,a,Shape.run,Shape.run,ite_eq_left rfl,ite_eq_left rfl,
      Shape.run_absent v,Shape.run_absent v]; rfl
  · funext s
    change _ = f.2 s ((ask q identity).2 s)
    rw [← (query_link h (Nat.le_refl _) f).2 s,
      ← (query_link h (Nat.le_refl _) identity).2 s]
    have p : (s.give d (f.2 s)).On (s.give d id) u := by
      refine ⟨fun _ _ => rfl,?_⟩
      simp [b]
    have r := (trace_real h (Nat.le_refl d)).1.once d u a _ _ p (ite_eq_left rfl)
    rw [show (s.give d (f.2 s)).unary d = f.2 s from ite_eq_left rfl] at r
    exact r

theorem Shape.reset_labels (d : Nat) (t : Shape) :
    ∀ j ∈ (Shape.run d (fun _ => .hole d) t).labels, j ∈ t.labels ∧ j ≠ d := by
  induction t with
  | name | hole => intro j h; cases h
  | lam _ ih => exact ih
  | app _ _ _ ih iu =>
    intro j h
    rcases List.mem_append.mp h with u | u
    · exact ⟨List.mem_append_left _ (ih _ u).1,(ih _ u).2⟩
    · exact ⟨List.mem_append_right _ (iu _ u).1,(iu _ u).2⟩
  | mark k t ih =>
    rw [Shape.run]
    split
    · intro j h; cases h
    · next e =>
      intro j h
      rcases List.mem_cons.mp h with rfl | u
      · exact ⟨List.mem_cons_self,e⟩
      · exact ⟨List.mem_cons_of_mem _ (ih _ u).1,(ih _ u).2⟩

theorem self_strict (h : Real (K i) d q) (c : Cold (K i) q)
    (p : Shape.Proper d (body d (context q))) :
    (trace d q).score < (ask q (context q)).1.score := by
  have z : ∀ j ∈ (body d (context q)).labels, j ∈ (trace d q).labels ∧ j ≠ d := by
    unfold body
    rw [context_run,ask_at h (Nat.le_refl _)]
    exact Shape.reset_labels _ _
  exact proper_strict h (Nat.le_refl _) (context_real h) (Nat.le_refl _) p
    (named h p.1) (cold_body (cold_context c) _) (fun j u => (z j u).1)
    (fun u => (z _ u).2 rfl)

end Matching.Callback
