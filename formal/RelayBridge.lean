import RelayReal

/-! Test a relation between two generated interpretations by
reflection and quotation. The rule on quoted arguments may be
weaker than the rule at ground type. -/
namespace Matching.Relay

def SameInk (s : Nat → Cell) := ∀ n, (s n).1 = (s 0).1

structure Bridge (R Q : Rule) : Prop where
  weak : ∀ {x y}, R x y → Q x y
  start : ∀ n, R (some (dot []),fun _ => .var n) (some (dot []),fun _ => .var n)
  more : ∀ {f g x y}, R f g → Q x y → ∀ a, R (attach f a x) (attach g a y)
  quote : ∀ {s t}, SameInk s → SameInk t → (∀ n, Q (s n) (t n)) → Q (wrap s) (wrap t)

variable {R Q : Rule} {a : Ty} {u : Image a}

theorem Bridge.check (B : Bridge R Q) (a : Ty) :
    (∀ x y, Rel R a x y → Q (down a x) (down a y)) ∧
    (∀ x y, R x y → Rel R a (up a x) (up a y)) := by
  induction a with
  | atom => exact ⟨fun _ _ h => B.weak h,fun _ _ h => h⟩
  | arr a b ha hb =>
    constructor
    · intro f g w
      rw [down_apply,down_apply]
      apply B.quote (fun _ => rfl) (fun _ => rfl)
      intro n
      exact hb.1 _ _ (w _ _ (ha.2 _ _ (B.start n)))
    · intro x y p s t q
      rw [apply_up,apply_up]
      exact hb.2 _ _ (B.more p (ha.1 _ _ q) _)

theorem Real.check (h : Real a u) (p q : Paint) (B : Bridge R Q)
    (no : R (none,fun _ => .con 0) (none,fun _ => .con 0))
    (yes : ∀ s j, R (some (dot (p j)),s) (some (dot (q j)),s)) :
    Rel R a (u p) (u q) :=
  h.compare p q no (fun a s l => (B.check a).2 _ _ (yes s l))

/-- If two quoted outputs agree at every test level, their lambda
codes agree too. The first interpretation does not read the level. -/
theorem wrap_same {s t : Nat → Cell} (h : ∀ n, s n = t n) : wrap s = wrap t :=
  congrArg wrap (funext h)

theorem wrap_words {s t : Nat → Cell} (h : ∀ n, (s n).2 = (t n).2) :
    (wrap s).2 = (wrap t).2 :=
  funext fun n => congrArg Code.lam (congrFun (h n) (n+1))

/-- For a property of just the outer head no assumption is needed
on an argument. The outer head cannot change on a successful
application. -/
theorem outer
    (step : ∀ {x y}, R x y → ∀ a f g, R (attach x a f) (attach y a g))
    (a : Ty) {x y : Cell} (h : R x y) : Rel R a (up a x) (up a y) := by
  induction a generalizing x y with
  | atom => exact h
  | arr a b _ ih =>
    intro u v _
    rw [apply_up,apply_up]
    exact ih (step h a _ _)

end Matching.Relay
