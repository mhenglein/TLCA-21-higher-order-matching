import CallbackLift

namespace Matching.Callback

def applyTo (m : Callbacks) (v : Operators) : Measure := fun j => ask (m j) (v j)
def atName (k : Nat) (v : Operators) : Measure := fun j => run (v j) (dot k)
def waitFor (k : Nat) (m : Callbacks) : Measure := fun j => run (context (m j)) (dot k)

structure Tests (i d : Nat) (m : Callbacks) : Prop where
  real : ∀ j, Real (K i) d (m j)
  test : ∀ n, d ≤ n → ∀ f : Unary, Real (D i) n f → Paid (fun j => ask (m j) f)

variable {E : List Nat} {i d k n : Nat} {m : Callbacks} {v : Operators}

theorem Tests.waiting (h : Tests i d m) (p : d ≤ k) : Paid (Callback.waitFor k m) :=
  h.test _ (Nat.le_succ_of_le p) _ (real_reset (real_dot _ (Nat.lt_succ_self k)))

theorem Tests.of_fresh (h : Tests i d m) :
    ∃ E : List Nat, E.length ≤ (trace d (m none)).score ∧ Fixed E m := by
  obtain ⟨L,b,z⟩ := h.test _ (Nat.le_succ d) _ (real_fresh _ (Nat.lt_succ_self d))
  exact ⟨L,b,z.map fun _ e => recognize (h.real _) (h.real _) (Nat.le_refl _) e⟩

theorem Strong.at_name (h : Strong E (D i) k v) : Safe E (atName k v) :=
  ((h.more (Nat.le_succ _)).apply (at_ground (real_dot _ (Nat.lt_succ_self k)))).safe

theorem Strong.unary (h : Strong E (D i) k v) : Sensitive (body k (v none)).score v :=
  Sensitive.map h.at_name.2 (fun _ e => identify (h.real _) (h.real _) (Nat.le_refl _) e)

theorem Strong.same (h : Strong E (D i) k v) : Fixed E v :=
  h.at_name.1.map fun _ e => identify (h.real _) (h.real _) (Nat.le_refl _) e

theorem same_context (h : Tests i d m) (p : d ≤ k) (j : Nat)
    (z : waitFor k m (some j) = waitFor k m none) : context (m (some j)) = context (m none) :=
  identify (context_real (h.real _)) (context_real (h.real _)) p z

theorem Tests.ignore (h : Tests i d m) (p : d ≤ k) (z : ¬ Live k (context (m none)))
    (v : Operators) : Paid (applyTo m v) := by
  have t := Sensitive.map (h.waiting p) (g := applyTo m v) (by
    intro j e
    have w := same_context h p j e
    have r : ¬ Live k (context (m (some j))) := by rw [w]; exact z
    unfold applyTo
    exact (ignores (h.real _) p r _ (reset (dot k))).trans
      (e.trans (ignores (h.real _) p z (reset (dot k)) (v none))))
  have eq : applyTo m v none = waitFor k m none := ignores (h.real _) p z (v none) (reset (dot k))
  unfold Paid
  rw [eq]
  exact t

theorem Tests.reset (h : Tests i d m) (p : d ≤ k) (g : Strong E (D i) k v)
    (e : v none = Callback.reset (run (v none) (dot k))) : Paid (applyTo m v) := by
  by_cases l : Live k (context (m none))
  · have t := Sensitive.pair (h.waiting p) g.unary (h := applyTo m v) (by
      intro j q c
      have r := same_context h p j q
      change ask _ _ = ask _ _
      rw [c]
      have a := congrArg (fun f => run f (run (v none) (dot k))) r
      simp only [context_run] at a
      exact (congrArg (ask (m (some j))) e).trans (a.trans (congrArg (ask (m none)) e).symm))
    apply t.more
    have eq : applyTo m v none = run (context (m none)) (run (v none) (dot k)) :=
      congrArg (ask (m none)) e
    rw [eq]
    exact live_price (context_real (h.real none)) p l _
  · exact h.ignore p l _

end Matching.Callback
