import CallbackApply

/-! Only three fixed experiments at one level are needed,
including when a testing context feeds results back into the input. -/
namespace Matching.Callback

structure Three (i d : Nat) (m : Callbacks) : Prop where
  real : ∀ j, Real (K i) d (m j)
  blank : Paid (waitFor d m)
  straight : Paid (fun j => ask (m j) identity)
  formal : Paid (fun j => ask (m j) (fresh d))

variable {i d n : Nat} {m : Callbacks}

theorem Tests.three (h : Tests i d m) : Three i d m :=
  ⟨h.real,h.waiting (Nat.le_refl _),h.test _ (Nat.le_refl _) _ (real_id _ _),
    h.test _ (Nat.le_succ _) _ (real_fresh _ (Nat.lt_succ_self _))⟩

theorem Three.reset (h : Three i d m) (x : Cell) :
    Paid (fun j => ask (m j) (Callback.reset x)) := by
  have p : Sensitive (body d (context (m none))).score (fun j => run (context (m j)) x) := by
    apply Sensitive.map h.blank
    intro j w
    exact congrArg (fun f => run f x) (identify (context_real (h.real (some j)))
      (context_real (h.real none)) (Nat.le_refl d) w)
  exact p.more (run_price (context_real (h.real none)) (Nat.le_refl d) x)

theorem Three.tests (h : Three i d m) : Tests i d m := by
  refine ⟨h.real,?_⟩
  intro n _ f u
  rcases cases_unary u (Nat.le_refl _) with ⟨e,_⟩ | e | p
  · have z := h.reset (run f (dot n))
    exact (congrArg (fun x => Paid (fun j => ask (m j) x)) e).mpr z
  · subst f
    exact h.straight
  · have z : Sensitive (trace d (m none)).score (fun j => ask (m j) f) :=
      Sensitive.map h.formal (fun j r => congrArg (fun x => ask x f)
        (recognize (h.real (some j)) (h.real none) (Nat.le_refl _) r))
    exact z.more (proper_score (h.real none) (Nat.le_refl d) u (Nat.le_refl n) p)

theorem Three.contextual (h : Three i d m) (t : Tm [K i] a) (c : Bool) :
    Paid (fun j => down a (value c (extendBy (a := K i) (m j) (names c)) t)) :=
  h.tests.reentry t c

end Matching.Callback
