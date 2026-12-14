import CallbackPoint

/-! A simultaneous interpretation of fresh ground and unary names.
A substitution changes the shape covariantly and the evaluation of
the names contravariantly. -/
namespace Matching.Callback

structure Map where
  tr : Shape → Shape
  act : Supply → Supply
  name : tr .name = .name
  lam : ∀ t, tr (.lam t) = .lam (tr t)
  app : ∀ c f t, tr (.app c f t) = .app c (tr f) (tr t)

structure Fixes (w : Map) (d : Nat) : Prop where
  hole : ∀ i, i < d → w.tr (.hole i) = .hole i
  mark : ∀ i, i < d → ∀ t, w.tr (.mark i t) = .mark i (w.tr t)
  ground : ∀ i, i < d → ∀ s, (w.act s).ground i = s.ground i
  unary : ∀ i, i < d → ∀ s, (w.act s).unary i = s.unary i

def Linked (w : Map) (x y : Cell) :=
  w.tr x.1 = y.1 ∧ ∀ s, x.2 (w.act s) = y.2 s

def Lift (w : Map) : (a : Ty) → Point a → Point a → Prop
  | .atom _, x, y => Linked w x y
  | a ⇒ b, f, g => ∀ x y : Point a, Lift w a x y → Lift w b (ap f x) (ap g y)

def Natural (d : Nat) (a : Ty) (x : Point a) :=
  ∀ w : Map, Fixes w d → Lift w a x x

variable {a b : Ty} {w : Map} {d n : Nat} {x y : Cell} {u v : Point a}

theorem Fixes.less (h : Fixes w n) (le : d ≤ n) : Fixes w d :=
  ⟨fun i p => h.hole i (Nat.lt_of_lt_of_le p le),
   fun i p => h.mark i (Nat.lt_of_lt_of_le p le),
   fun i p => h.ground i (Nat.lt_of_lt_of_le p le),
   fun i p => h.unary i (Nat.lt_of_lt_of_le p le)⟩

theorem Natural.more (h : Natural d a u) (le : d ≤ n) : Natural n a u :=
  fun w f => h w (f.less le)

theorem Natural.applied {f : Point (a ⇒ b)} (h : Natural d (a ⇒ b) f)
    (g : Natural d a u) : Natural d b (ap f u) := by
  intro w p
  have t := h w p
  rw [Lift] at t
  exact t _ _ (g w p)

theorem Linked.attach {r t : Cell} (h : Linked w x y) (g : Linked w r t)
    (c : Bool) (a : Ty) : Linked w (attach c a x r) (attach c a y t) := by
  constructor
  · simp only [Callback.attach,w.app,h.1,g.1]
  · intro s
    simp only [Callback.attach,h.2,g.2]

theorem linked_plain (w : Map) (s : Spine) : Linked w (plain s) (plain s) :=
  ⟨w.name,fun _ => rfl⟩

theorem linked_wrap {f g : Nat → Cell} (h : ∀ i, Linked w (f i) (g i)) :
    Linked w (wrap f) (wrap g) := by
  constructor
  · exact (w.lam _).trans (congrArg Shape.lam (h 0).1)
  · intro s
    funext i
    exact congrArg Code.lam (congrFun ((h i).2 s) (i+1))

theorem lift_view (w : Map) (a : Ty) :
    (∀ c x y, Linked w x y → Lift w a (up a c x) (up a c y)) ∧
    (∀ u v, Lift w a u v → Linked w (down a u) (down a v)) := by
  induction a with
  | atom => exact ⟨fun _ _ _ h => h,fun _ _ h => h⟩
  | arr a b ih iu =>
    constructor
    · intro c x y h
      rw [Lift]
      exact fun _ _ g => iu.1 _ _ _ (h.attach (ih.2 _ _ g) _ _)
    · intro f g h
      rw [Lift] at h
      rw [down_ap,down_ap]
      exact linked_wrap fun i => iu.2 _ _ (h _ _ (ih.1 _ _ _ (linked_plain _ _)))

theorem natural_plain (a : Ty) (d : Nat) (c : Bool) (s : Spine) :
    Natural d a (up a c (plain s)) :=
  fun w _ => (lift_view w a).1 _ _ _ (linked_plain _ _)

theorem natural_dot (i : Nat) (p : n < d) : Natural d (O i) (dot n) :=
  fun _ f => ⟨f.hole _ p,f.ground _ p⟩

theorem natural_fresh (i : Nat) (p : n < d) : Natural d (D i) (fresh n) := by
  intro w f
  intro x y h
  have g : Linked w x y := h
  refine ⟨(f.mark _ p _).trans (congrArg (Shape.mark _) g.1),?_⟩
  intro s
  change (w.act s).unary n (x.2 (w.act s)) = s.unary n (y.2 s)
  exact congr (f.unary _ p s) (g.2 s)

end Matching.Callback
