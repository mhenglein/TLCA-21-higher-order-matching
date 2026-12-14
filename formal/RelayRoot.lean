import RelayRepaint

/-! Information carried by a successful outer head. A transmitting
unary map preserves the ink of every input head, even in an argument
printed under lambdas. -/
namespace Matching.Relay

def Contains (j : Ink) (x y : Cell) :=
  ∀ c, x.1 = some c → x = y ∨ j ∈ c.inks

theorem remember (l : Ink) : Bridge (Contains l) (Contains l) where
  weak := fun p => p
  start := fun _ _ _ => .inl rfl
  more := by
    intro f g x y h k a c e
    obtain ⟨u,v,p,q,rfl⟩ := peel e
    rcases h _ p with rfl | m
    · rcases k _ q with rfl | m
      · exact .inl rfl
      · exact .inr (List.mem_append_right u.inks m)
    · exact .inr (List.mem_append_left v.inks m)
  quote := by
    intro s t p _ h c e
    by_cases l' : l ∈ c.inks
    · exact .inr l'
    · exact .inl (wrap_same fun n => (h n _ ((p n).trans e)).resolve_right l')

variable {i : Nat} {u : Image (Star.U i)} {p : Paint} {x : Cell} {v c : Print}

theorem carries (g : Real (Star.U i) u) (h : (unary (u p) x).1 = some c)
    (r : (unary (u p) hole).1 = none) (e : x.1 = some v) : v.inks ⊆ c.inks := by
  intro l m
  have j := g.check p p (remember l) (fun _ _ => .inl rfl) (fun _ _ _ _ => .inl rfl)
  have q : Contains l x hole := by intro _ k; rw [e] at k; cases k; exact .inr m
  rcases j x hole q c h with k | w
  · change unary (u p) x = unary (u p) hole at k
    rw [k,r] at h; cases h
  · exact w

def Root (U : Ink → Prop) (A : Cell → Prop) (x y : Cell) :=
  ∀ c v, x.1 = some c → y.1 = some v → c.first = v.first ∨ U c.first ∨ A x

theorem Root.same (U : Ink → Prop) (A : Cell → Prop) {a : Ty} {w : Image a}
    (g : Real a w) (p : Paint) : Rel (Root U A) a (w p) (w p) := by
  apply g.compare
  · intro _ _ e; cases e
  · intro b s j
    have step (b : Ty) (x y : Cell) (e : ∀ c v, x.1 = some c → y.1 = some v →
        c.first = v.first) : Rel (Root U A) b (up b x) (up b y) := by
      induction b generalizing x y with
      | atom => exact fun c v h k => .inl (e c v h k)
      | arr a b _ ih =>
        intro r t _
        rw [apply_up,apply_up]
        apply ih
        intro c v h k
        obtain ⟨u,_,f,_,rfl⟩ := peel h
        obtain ⟨w,_,l,_,rfl⟩ := peel k
        exact e u w f l
    apply step
    intro _ _ l k
    cases l; cases k; rfl

abbrev Id (i : Nat) : Point (Star.U i) := ⟨id,id⟩

theorem Root.input {g : Point (Star.U i)} {U : Ink → Prop} {A : Cell → Prop}
    (h : ∀ x c, (unary g x).1 = some c → unary g x = x ∨ U c.first ∨ A (unary g x)) :
    Rel (Root U A) (Star.U i) g (Id i) := by
  intro x y r c v e k
  rcases h x c e with w | o
  · change unary g x = _ at w
    change (unary g x).1 = _ at e
    change _ ∨ _ ∨ A (unary g x)
    rw [w] at e ⊢
    exact r c v e k
  · exact .inr o

end Matching.Relay
