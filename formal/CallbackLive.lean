import CallbackChain

namespace Matching.Callback

variable {i d k m : Nat} {t x : Shape} {f : Unary} {q : Query} {r : Row m} {w : Word m}

theorem Shape.plug_contains (l : k ∈ t.holes) (h : d ∈ x.holes) :
    d ∈ (Shape.plug k x t).holes := by
  induction t with
  | name => cases l
  | hole j =>
    obtain rfl := List.mem_singleton.mp l
    rw [Shape.plug,ite_eq_left rfl]; exact h
  | lam _ ih | mark _ _ ih => exact ih l
  | app _ _ _ ih iu => exact List.mem_append.mpr ((List.mem_append.mp l).imp ih iu)

theorem Shape.run_lit (l : k ∈ t.labels) {f : Shape → Shape} (h : ∀ x, (f x).lit = true) :
    (Shape.run k f t).lit = true := by
  induction t with
  | name | hole => cases l
  | lam _ ih => exact ih l
  | mark j u ih =>
    rw [Shape.run]
    split
    · apply h
    · next e => exact ih ((List.mem_cons.mp l).resolve_left (Ne.symm e))
  | app c _ _ ih iu =>
    rw [Shape.run,Shape.lit]
    simp only [Bool.or_eq_true]
    rcases List.mem_append.mp l with u | u
    · exact .inl (.inr (ih u))
    · exact .inr (iu u)

theorem Open.live (h : Full i d r) (p : Open d r w) : Live d (chain r w) := by
  induction w with
  | nil => exact List.mem_cons_self
  | cons j w ih =>
    obtain ⟨l,b⟩ := open_cons.mp p
    change d ∈ (run (context (r j)) (along r w (dot d))).1.holes
    rw [run_at (context_real (h j)) (Nat.le_refl d)]
    exact Shape.plug_contains l (ih b)

theorem named (h : Real (K i) d q) (p : Live d (context q)) : d ∈ (trace d q).labels := by
  apply Classical.byContradiction
  intro z
  have eq : run (context q) (dot d) = ask q identity :=
    (inactive h (Nat.le_refl _) z (reset (dot d))).trans
      (inactive h (Nat.le_refl _) z identity).symm
  unfold Live body at p
  rw [eq] at p
  have w : Honest d (ask q identity) := (h.apply (real_id _ _)).cell
  exact Nat.lt_irrefl _ (w.1.closed.1 _ p)

theorem burns (h : Real (K i) d q) (p : Live d (context q))
    (t : ∀ x, (f.1 x).lit = true) : (ask q f).1.lit = true := by
  rw [ask_at h (Nat.le_refl d)]
  exact Shape.run_lit (named h p) t

def muted : Cell := plain (fun _ => .con 0)

def Shadow (d : Nat) (r : Row m) (w : Word m) (x : Cell) :=
  (Open d r w → x.1.lit = true) ∧ (¬Open d r w → x = along r w muted)

theorem enter_shadow (h : Full i d r) (j : Fin m)
    (p : ∀ x, Shadow d r w (run f x)) : Shadow d r (j :: w) (ask (r j) f) := by
  constructor
  · intro u
    obtain ⟨l,b⟩ := open_cons.mp u
    exact burns (h j) l (fun x => (p ⟨x,fun _ _ => .con 0⟩).1 b)
  · intro u
    rw [cons,context_run]
    by_cases l : Live d (context (r j))
    · have b : ¬ Open d r w := fun z => u (open_cons.mpr ⟨l,z⟩)
      have e : f = reset (along r w muted) := eta_unary fun x => (p x).2 b
      rw [e]
    · exact ignores (h j) (Nat.le_refl _) l _ _

end Matching.Callback
