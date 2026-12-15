import CallbackValue

namespace Matching.Callback

variable {i k d : Nat} {f : Unary} {m : Query} {x : Cell}

def insert (k : Nat) (x : Cell) : Map :=
  ⟨Shape.plug k x.1,fun s => s.put k (x.2 s),rfl,fun _ => rfl,fun _ _ _ => rfl⟩

def install (k : Nat) (f : Unary) : Map :=
  ⟨Shape.run k f.1,fun s => s.give k (f.2 s),rfl,fun _ => rfl,fun _ _ _ => rfl⟩

theorem insert_fixes (k : Nat) (x : Cell) : Fixes (insert k x) k :=
  ⟨fun _ h => ite_eq_right (Nat.ne_of_lt h),fun _ _ _ => rfl,
    fun _ h _ => ite_eq_right (Nat.ne_of_lt h),fun _ _ _ => rfl⟩

theorem install_fixes (k : Nat) (f : Unary) : Fixes (install k f) k :=
  ⟨fun _ _ => rfl,fun _ h _ => ite_eq_right (Nat.ne_of_lt h),
    fun _ _ _ => rfl,fun _ h _ => ite_eq_right (Nat.ne_of_lt h)⟩

theorem dot_link (k : Nat) (x : Cell) : Linked (insert k x) (dot k) x :=
  ⟨ite_eq_left rfl,fun _ => ite_eq_left rfl⟩

theorem fresh_link (i k : Nat) (f : Unary) : Lift (install k f) (D i) (fresh k) f := by
  intro x y g
  have q : Linked (install k f) x y := g
  constructor
  · exact (ite_eq_left rfl).trans (congrArg f.1 q.1)
  · intro s
    change ((install k f).act s).unary k (x.2 ((install k f).act s)) = f.2 s (y.2 s)
    exact congr (ite_eq_left rfl) (q.2 s)

theorem unary_link (h : Real (D i) d f) (p : d ≤ k) (x : Cell) :
    Linked (insert k x) (run f (dot k)) (run f x) :=
  h.natural _ ((insert_fixes k x).less p) _ _ (dot_link k x)

theorem query_link (h : Real (K i) d m) (p : d ≤ k) (f : Unary) :
    Linked (install k f) (ask m (fresh k)) (ask m f) :=
  h.natural _ ((install_fixes k f).less p) _ _ (fresh_link i k f)

theorem linked_same {w : Map} {x y z : Cell} (h : Linked w x y) (g : Linked w x z) : y = z :=
  Prod.ext (h.1.symm.trans g.1) (funext (fun s => (h.2 s).symm.trans (g.2 s)))

theorem identify {g : Unary} (h : Real (D i) d f) (r : Real (D i) d g) (p : d ≤ k)
    (z : run f (dot k) = run g (dot k)) : f = g := by
  apply eta_unary
  intro x
  have l := unary_link h p x
  rw [z] at l
  exact linked_same l (unary_link r p x)

theorem recognize {u : Query} (h : Real (K i) d m) (r : Real (K i) d u) (p : d ≤ k)
    (z : ask m (fresh k) = ask u (fresh k)) : m = u := by
  have eq (v : Unary) : ask m v = ask u v := by
    have l := query_link h p v
    rw [z] at l
    exact linked_same l (query_link r p v)
  apply Prod.ext
  · funext t
    exact congrArg Prod.fst (eq ⟨t,fun _ => id⟩)
  · funext s x
    exact congrFun (congrArg Prod.snd (eq ⟨id,fun _ => x⟩)) s

end Matching.Callback
