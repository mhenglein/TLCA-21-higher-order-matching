import CallbackStatic
import Rank

namespace Matching.Callback

variable {E : List Nat} {d n i k : Nat} {a b : Ty} {x : Family a} {u : Point a}

theorem transport {f : Operators} {v : Measure} (h : ∀ j, Real (D 0) d (f j))
    (p : Safe E (atName d f)) (g : Safe E v) : Safe E (fun j => run (f j) (v j)) := by
  have z (j : Nat) (e : atName d f (some j) = atName d f none) : f (some j) = f none :=
    identify (h _) (h _) (Nat.le_refl _) e
  refine ⟨p.1.both g.1 (fun j e q => congr (congrArg run (z j e)) q),?_⟩
  by_cases l : Live d (f none)
  · have c : Sensitive ((body d (f none)).score + (v none).1.score) (fun j => run (f j) (v j)) :=
      Sensitive.pair p.2 g.2 (fun j e q => congr (congrArg run (z j e)) q)
    exact c.more (live_price (h none) (Nat.le_refl _) l _)
  · have c : Sensitive (body d (f none)).score (fun j => run (f j) (v j)) := by
      apply Sensitive.map p.2
      intro j e
      rw [z j e,fixed_reset (h none) (Nat.le_refl _) l]
      rfl
    exact c.more (run_price (h none) (Nat.le_refl _) _)

theorem feed_ground {f : Family (O i ⇒ b)} {v : Measure}
    (h : Static E (O i ⇒ b) d f) (p : Strong E (O i) d v) : Static E b d (use f v) := by
  induction b generalizing d with
  | atom j =>
    have g := h.2 _ (Nat.le_succ d) _ (real_dot i (Nat.lt_succ_self _)) (cold_dot _ _)
    have r : ∀ j, Real (D 0) d (f j) := h.real
    exact ⟨fun _ => (h.real _).apply (p.real _),transport r (Strong.safe g) p.safe⟩
  | arr b c _ ih =>
    refine ⟨fun j => (h.real j).apply (p.real j),?_⟩
    intro n l z g e
    exact ih (static_cross (h.more l) g e) (p.more l)

theorem Static.low (h : Static E a d x) (l : a.order ≤ 2) : Strong E a d x := by
  induction a generalizing d with
  | atom => exact h
  | arr a b _ ih =>
    obtain ⟨p,q⟩ := Nat.max_le.mp l
    cases a with
    | atom =>
      refine ⟨h.real,?_⟩
      intro n le v g
      exact ih (feed_ground (h.more le) g) q
    | arr a b =>
      have u := a.pos
      simp only [Ty.order] at p
      omega

theorem trusted_low (h : Real a d u) (l : a.order ≤ 2) : Trusted d a u :=
  fun _ => (static_const h).low l

end Matching.Callback
