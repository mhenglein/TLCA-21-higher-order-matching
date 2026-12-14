import CallbackProbe

namespace Matching.Callback

variable {i d k : Nat} {f : Unary} {m : Query}

def Live (k : Nat) (f : Unary) := k ∈ (body k f).holes

theorem fixed_reset (h : Real (D i) d f) (p : d ≤ k) (z : ¬ Live k f) :
    f = reset (run f (dot k)) := by
  apply eta_unary
  intro x
  obtain ⟨a,b⟩ := unary_link h p x
  refine Prod.ext ?_ ?_
  · exact a.symm.trans (Shape.plug_absent z)
  · funext s
    exact (b s).symm.trans ((body_real h p).1.depends _ _ (Supply.no_hole _ _ z))

theorem live_id (h : Real (D i) d f) (p : d ≤ k) (z : Live k f)
    (e : (body k f).size = 0) : f = identity := by
  have eq := Shape.identity (body_real h p).2 z e
  exact identify h (real_id i d) p
    (Prod.ext eq (funext ((body_real h p).1.direct k eq)))

theorem cases_unary (h : Real (D i) d f) (p : d ≤ k) :
    (f = reset (run f (dot k)) ∧ ¬ Live k f) ∨
      f = identity ∨ Shape.Proper k (body k f) := by
  by_cases l : Live k f
  · by_cases e : (body k f).size = 0
    · exact .inr (.inl (live_id h p l e))
    · exact .inr (.inr ⟨l,Nat.pos_of_ne_zero e⟩)
  · exact .inl ⟨fixed_reset h p l,l⟩

theorem run_price (h : Real (D i) d f) (p : d ≤ k) (x : Cell) :
    (body k f).score ≤ (run f x).1.score := by
  rw [run_at h p]
  exact Shape.plug_score _ _ _

theorem live_price (h : Real (D i) d f) (p : d ≤ k) (l : Live k f) (x : Cell) :
    (body k f).score + x.1.score ≤ (run f x).1.score := by
  rw [run_at h p]
  exact Shape.plug_sum (body_real h p).2 l _

theorem inactive (h : Real (K i) d m) (p : d ≤ k) (l : k ∉ (trace k m).labels)
    (v : Unary) : ask m v = ask m (fresh k) := by
  obtain ⟨a,b⟩ := query_link h p v
  refine Prod.ext (a.symm.trans (Shape.run_absent l)) ?_
  funext s
  exact (b s).symm.trans ((trace_real h p).1.depends _ _ (Supply.no_label _ _ l))

theorem trace_live {t : Shape} (p : k ∈ t.labels) :
    k ∈ (Shape.run k (fun _ => .hole k) t).holes := by
  induction t with
  | name | hole => cases p
  | lam _ ih => exact ih p
  | app _ _ _ ih iu => exact List.mem_append.mpr ((List.mem_append.mp p).imp ih iu)
  | mark j t ih =>
    rw [Shape.run]
    split
    · exact List.mem_cons_self
    · next e => exact ih ((List.mem_cons.mp p).resolve_left (Ne.symm e))

theorem active (h : Real (K i) d m) (p : d ≤ k) (z : ¬ Live k (context m)) :
    k ∉ (trace k m).labels := by
  intro l
  apply z
  unfold Live body
  rw [context_run,ask_at h p]
  exact trace_live l

theorem ignores (h : Real (K i) d m) (p : d ≤ k) (z : ¬ Live k (context m))
    (v w : Unary) : ask m v = ask m w :=
  (inactive h p (active h p z) v).trans (inactive h p (active h p z) w).symm

end Matching.Callback
