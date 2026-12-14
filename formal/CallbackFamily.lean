import CallbackChanges

namespace Matching.Callback

def use (f : Family (a ⇒ b)) (x : Family a) : Family b := fun j => ap (f j) (x j)
def read (x : Family a) : Measure := fun j => down a (x j)

def Strong (E : List Nat) : (a : Ty) → Nat → Family a → Prop
  | .atom i, d, x => (∀ j, Real (.atom i) d (x j)) ∧ Safe E x
  | a ⇒ b, d, f => (∀ j, Real (a ⇒ b) d (f j)) ∧
      ∀ n, d ≤ n → ∀ x, Strong E a n x → Strong E b n (use f x)

variable {E : List Nat} {d n i : Nat} {a b : Ty} {x : Family a} {z : Measure}

theorem Strong.real (p : Strong E a d x) (j : Mode) : Real a d (x j) := by
  cases a <;> exact p.1 j

theorem Strong.more (h : Strong E a d x) (le : d ≤ n) : Strong E a n x := by
  cases a with
  | atom => exact ⟨fun j => (h.1 j).more le,h.2⟩
  | arr => exact ⟨fun j => (h.1 j).more le,fun _ l => h.2 _ (Nat.le_trans le l)⟩

theorem Strong.apply {f : Family (a ⇒ b)} (h : Strong E (a ⇒ b) d f) (g : Strong E a d x) :
    Strong E b d (use f x) := h.2 d (Nat.le_refl _) _ g

theorem Strong.safe (p : Strong E (O i) d z) : Safe E z := p.2

theorem at_ground {u : Cell} (p : Real (O i) d u) :
    Strong E (O i) d (fun _ => u) := ⟨fun _ => p,safe_const _⟩

def new (a : Ty) (d : Nat) := up a false (dot d)

theorem under {u : Point (a ⇒ b)} (h : Real (a ⇒ b) d u) (i : Nat) :
    Linked (insert d (plain (fun _ => .var i)))
      (down b (ap u (new a d))) (down b (ap u (probe a i))) := by
  have w := h.natural _ (insert_fixes d (plain (fun _ => .var i)))
  rw [Lift] at w
  exact (lift_view _ _).2 _ _ (w _ _ ((lift_view _ _).1 _ _ _ (dot_link _ _)))

theorem quote_eq {u v : Point (a ⇒ b)} (h : Real (a ⇒ b) d u) (g : Real (a ⇒ b) d v)
    (q : down b (ap u (new a d)) = down b (ap v (new a d))) :
    down _ u = down _ v := by
  rw [down_ap,down_ap]
  apply congrArg wrap
  funext i
  have l := under h i
  rw [q] at l
  exact linked_same l (under g i)

theorem quote_score {u : Point (a ⇒ b)} (h : Real (a ⇒ b) d u) :
    (down b (ap u (new a d))).1.score = (down _ u).1.score := by
  have e : Shape.plug d .name (down b (ap u (new a d))).1 =
      (down b (ap u (probe a 0))).1 := (under h 0).1
  change _ = (down b (ap u (probe a 0))).1.score
  rw [← e]
  obtain ⟨p,r,l⟩ := Shape.plug_tie d (s := .name) rfl (down b (ap u (new a d))).1
  simp [Shape.score,Shape.rebate,p,l,r]

theorem quote_safe {u : Family (a ⇒ b)} (h : ∀ j, Real (a ⇒ b) d (u j))
    (p : Safe E (fun j => down b (ap (u j) (new a d)))) : Safe E (read u) := by
  refine ⟨p.1.map (fun _ e => quote_eq (h _) (h _) e),?_⟩
  unfold Paid read
  rw [← quote_score (h none)]
  exact Sensitive.map p.2 (fun _ e => quote_eq (h _) (h _) e)

end Matching.Callback
