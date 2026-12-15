import CallbackNatural

namespace Matching.Callback

def Supply.On (s t : Supply) (q : Shape) :=
  (∀ i ∈ q.holes, s.ground i = t.ground i) ∧ (∀ i ∈ q.labels, s.unary i = t.unary i)

structure Faith (d : Nat) (x : Cell) : Prop where
  closed : x.1.Closed d
  direct : ∀ i, x.1 = .hole i → ∀ s, x.2 s = s.ground i
  depends : ∀ s t, s.On t x.1 → x.2 s = x.2 t
  once : ∀ i u, x.1 = .mark i u → ∀ s t, s.On t u → t.unary i = id →
    x.2 s = s.unary i (x.2 t)

def Honest (d : Nat) (x : Cell) := Faith d x ∧ x.1.Ground

variable {d n : Nat} {x y : Cell}

theorem Faith.more (h : Faith d x) (le : d ≤ n) : Faith n x :=
  ⟨h.closed.mono le,h.direct,h.depends,h.once⟩

theorem faithful_plain (d : Nat) (z : Spine) : Honest d (plain z) :=
  ⟨⟨by simp [plain,Shape.Closed,Shape.holes,Shape.labels],(by intro _ h; cases h),
    (fun _ _ _ => rfl),by intro _ _ q; cases q⟩,Or.inl rfl⟩

theorem faithful_dot (p : n < d) : Honest d (dot n) := by
  refine ⟨⟨?_,?_,?_,?_⟩,Or.inr (Or.inl ⟨_,rfl⟩)⟩
  · simp [dot,Shape.Closed,Shape.holes,Shape.labels,p]
  · intro i h; cases h; exact fun _ => rfl
  · exact fun _ _ h => h.1 _ List.mem_cons_self
  · intro _ _ h; cases h

theorem faithful_fresh (p : n < d) (h : Faith d x) : Honest d (run (fresh n) x) := by
  refine ⟨⟨Shape.closed_mark.mpr ⟨p,h.closed⟩,?_,?_,?_⟩,Or.inr (Or.inr (Nat.zero_lt_succ _))⟩
  · intro _ g; cases g
  · intro s t g
    change s.unary n (x.2 s) = t.unary n (x.2 t)
    exact congr (g.2 _ List.mem_cons_self)
      (h.depends s t ⟨g.1,fun _ m => g.2 _ (List.mem_cons_of_mem _ m)⟩)
  · intro i u e s t r g
    cases e
    change s.unary _ (x.2 s) = s.unary _ (t.unary _ (x.2 t))
    rw [g,h.depends _ _ r]; rfl

theorem Faith.both (h : Faith d x) (g : Faith d y) (c : Bool) (a : Ty) :
    Honest d (attach c a x y) := by
  refine ⟨⟨Shape.closed_app.mpr ⟨h.closed,g.closed⟩,?_,?_,?_⟩,Or.inr (Or.inr (Nat.zero_lt_succ _))⟩
  · intro _ u; cases u
  · intro s t p
    have v := h.depends s t ⟨fun _ m => p.1 _ (List.mem_append_left _ m),
      fun _ m => p.2 _ (List.mem_append_left _ m)⟩
    have u := g.depends s t ⟨fun _ m => p.1 _ (List.mem_append_right _ m),
      fun _ m => p.2 _ (List.mem_append_right _ m)⟩
    simp only [attach,v,u]
  · intro _ _ e; cases e

theorem faithful_wrap {f : Nat → Cell} (l : ∀ i, (f i).1 = (f 0).1)
    (h : ∀ i, Faith d (f i)) : Faith d (wrap f) := by
  refine ⟨(h 0).closed,?_,?_,?_⟩
  · intro _ e; cases e
  · intro s t p
    funext i
    have g : s.On t (f i).1 := by rw [l]; exact p
    exact congrArg Code.lam (congrFun ((h i).depends s t g) (i+1))
  · intro _ _ e; cases e

def Supply.put (s : Supply) (i : Nat) (x : Spine) : Supply :=
  ⟨fun j => if j = i then x else s.ground j,s.unary⟩

def Supply.give (s : Supply) (i : Nat) (x : Spine → Spine) : Supply :=
  ⟨s.ground,fun j => if j = i then x else s.unary j⟩

theorem Supply.no_hole (s : Supply) (v : Spine) {q : Shape} (h : n ∉ q.holes) :
    (s.put n v).On s q :=
  ⟨fun _ m => ite_eq_right (by rintro rfl; exact h m),fun _ _ => rfl⟩

theorem Supply.no_label (s : Supply) (v : Spine → Spine) {q : Shape} (h : n ∉ q.labels) :
    (s.give n v).On s q :=
  ⟨fun _ _ => rfl,fun _ m => ite_eq_right (by rintro rfl; exact h m)⟩

end Matching.Callback
