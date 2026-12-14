import CallbackSupply

namespace Matching.Callback

def Real : (a : Ty) → Nat → Point a → Prop
  | .atom i, d, x => Natural d (.atom i) x ∧ Honest d x
  | a ⇒ b, d, f => Natural d (a ⇒ b) f ∧
    ∀ n, d ≤ n → ∀ x : Point a, Real a n x → Real b n (ap f x)

variable {d n i : Nat} {a b : Ty} {x : Point a} {z : Cell}

theorem Real.natural (h : Real a d x) : Natural d a x := by cases a <;> exact h.1

theorem Real.more (h : Real a d x) (le : d ≤ n) : Real a n x := by
  cases a with
  | atom => exact ⟨h.1.more le,h.2.1.more le,h.2.2⟩
  | arr => exact ⟨h.1.more le,fun m l => h.2 m (Nat.le_trans le l)⟩

theorem Real.apply {f : Point (a ⇒ b)} (h : Real (a ⇒ b) d f) (g : Real a d x) :
    Real b d (ap f x) := h.2 d (Nat.le_refl _) _ g

theorem real_view (a : Ty) :
    (∀ d c (z : Cell), Natural d (O 0) z → Honest d z → Real a d (up a c z)) ∧
    (∀ d x, Real a d x → Faith d (down a x)) := by
  induction a with
  | atom => exact ⟨fun _ _ _ g h => ⟨g,h⟩,fun _ _ h => h.2.1⟩
  | arr a b ih iu =>
    constructor
    · intro d c z g h
      have nat (w : Map) (p : Fixes w d) := (lift_view w (a ⇒ b)).1 c z z (g w p)
      refine ⟨nat,?_⟩
      intro n le x u
      rw [ap_up]
      refine iu.1 _ _ _ ?_ ((h.1.more le).both (ih.2 _ _ u) c a)
      intro w p
      have q : Linked w z z := g w (p.less le)
      exact q.attach ((lift_view w _).2 _ _ (u.natural w p)) _ _
    · intro d f h
      rw [down_ap]
      refine faithful_wrap (down_constant f) ?_
      intro n
      exact iu.2 _ _ (h.apply (ih.1 d false (plain (fun _ => .var n)) (natural_plain (O 0) d false _) (faithful_plain _ _)))

theorem real_rigid (a : Ty) (d : Nat) (c : Bool) (s : Spine) : Real a d (up a c (plain s)) :=
  (real_view a).1 d c _ (natural_plain (O 0) d false s) (faithful_plain _ _)

theorem Real.down (h : Real a d x) : Faith d (down a x) := (real_view a).2 _ _ h

theorem Real.cell (h : Real (O i) d z) : Honest d z := h.2

theorem real_dot (i : Nat) (p : n < d) : Real (O i) d (dot n) :=
  ⟨natural_dot i p,faithful_dot p⟩

theorem real_fresh (i : Nat) (p : n < d) : Real (D i) d (fresh n) := by
  refine ⟨natural_fresh i p,?_⟩
  intro m le x h
  exact ⟨((natural_fresh i p).more le).applied h.natural,
    faithful_fresh (Nat.lt_of_lt_of_le p le) h.cell.1⟩

theorem real_id (i d : Nat) : Real (D i) d identity := by
  refine ⟨?_,fun _ _ _ h => h⟩
  exact fun _ _ _ _ h => h

theorem real_reset (h : Real (O i) d z) : Real (D i) d (reset z) :=
  ⟨fun _ f _ _ _ => h.natural _ f,fun _ l _ _ => h.more l⟩

end Matching.Callback
