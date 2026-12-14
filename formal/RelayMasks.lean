import RelayBudget

/-! A fresh probe changes the level in the ordinary interpretation.
It never changes the first interpretation. One support therefore
gives equality at every level by the equality case of Smaller. -/
namespace Matching.Relay

open Profile (Mask Keeps full)

theorem GoodAt.wrap {s : Mask → Nat → Cell} (p : ∀ m, SameInk (s m))
    (h : ∀ n, GoodAt (fun m => s m n)) : GoodAt (fun m => Relay.wrap (s m)) := by
  have tie (m : Mask) (c b : Print)
      (x : (s full 0).1 = some c) (y : (s m 0).1 = some b) (k : b.size = c.size) :
      Relay.wrap (s m) = Relay.wrap (s full) := by
    apply wrap_same
    intro n
    obtain ⟨a,e,_,q⟩ := (h n).1 m c ((p _ _).trans x)
    have eq : some b = some a := ((p _ _).trans y).symm.trans e
    cases eq
    exact q k
  constructor
  · intro m c e
    obtain ⟨b,g,l,_⟩ := (h 0).1 m c e
    exact ⟨b,g,l,tie m c b e g⟩
  · intro c e
    obtain ⟨L,B,u,w,g⟩ := (h 0).2 c e
    exact ⟨L,B,u,w,fun m z => tie m c c e ((congrArg Prod.fst (g m z)).trans e) rfl⟩

abbrev Family (a : Ty) := Mask → Image a

def Good : (a : Ty) → Family a → Prop
  | .atom _, u => ∀ p, GoodAt (fun m => u m p)
  | .arr a b, f => ∀ s, ∀ u : Family a, (∀ m, Real a (u m)) → Good a u →
      Good b (fun m => use (paint (f m) s) (u m))

variable {a b : Ty} {u : Family a} {g : Family (a ⇒ b)}

theorem Good.paint (h : Good a u) (s : Paint) : Good a (fun m => Relay.paint (u m) s) := by
  cases a with
  | atom => exact fun p => h (p ∘ s)
  | arr => exact fun p => h (p ∘ s)

theorem Good.use (h : Good (a ⇒ b) g) (r : ∀ m, Real a (u m)) (q : Good a u) :
    Good b (fun m => Relay.use (g m) (u m)) := h id u r q

theorem good_view (a : Ty) :
    (∀ v : Family a, Good a v → ∀ p, GoodAt (fun m => down a (v m p))) ∧
    (∀ s : Mask → Paint → Cell, (∀ p, GoodAt (fun m => s m p)) →
      Good a (fun m p => up a (s m p))) := by
  induction a with
  | atom => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr a b ha hb =>
    constructor
    · intro f h p
      simp only [down_apply]
      apply GoodAt.wrap (fun _ _ => rfl)
      intro n
      let v := origin a (fun _ => .var n) []
      have r : Real a v := .name _ _ _
      have y : Good a (fun _ => v) := ha.2 _ (fun _ => fixed _)
      exact hb.1 _ (h p _ (fun _ => r) y) id
    · intro s q p v _ h
      apply hb.2 (fun m l => attach (s m (l ∘ p)) a (down a (v m l)))
      intro l
      exact (q _).attach (ha.1 _ h l) a

theorem named_good (a : Ty) (s : Spine) (l : Ink) :
    Good a (fun _ => origin a s l) :=
  (good_view a).2 _ (fun _ => fixed _)

theorem void_good (a : Ty) : Good a (fun _ _ => emptyPoint a) := by
  induction a with
  | atom => exact fun _ => fixed _
  | arr a b _ ih => exact fun _ _ _ _ => ih

end Matching.Relay
