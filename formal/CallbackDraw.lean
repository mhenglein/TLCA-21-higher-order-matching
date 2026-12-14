import CallbackSmall

namespace Matching.Callback

open Visibility (heads)

def Size (x : Cell) := ∀ s n, x.1.size + 1 = heads (x.2 s n)

def Sized : (a : Ty) → Point a → Prop
  | .atom _, x => Size x
  | a ⇒ b, f => ∀ x, Sized a x → Sized b (ap f x)

variable {Γ : Ctx} {a : Ty} {x y : Cell}

theorem Size.app (h : Size x) (q : Size y) (a : Ty) :
    Size (attach false a x y) := by
  intro s n
  change x.1.size + y.1.size + 1 + 1 = heads (x.2 s n) + heads (y.2 s n)
  rw [← h,← q]; omega

theorem size_view (a : Ty) :
    (∀ x, Sized a x → Size (down a x)) ∧
    (∀ z, Size z → Sized a (up a false z)) := by
  induction a with
  | atom => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr a b ha hb =>
    constructor
    · intro f h s n
      have p := hb.1 _ (h (probe a n) (ha.2 _ (fun _ _ => rfl))) s (n+1)
      rw [down_constant] at p
      exact p
    · intro z h x g
      exact hb.2 _ (h.app (ha.1 _ g) _)

theorem size_term (t : Tm Γ a) (e : Env Γ)
    (h : ∀ {b} (x : Var Γ b), Sized b (e x)) : Sized a (value false e t) := by
  induction t with
  | var x => exact h x
  | con j => exact (size_view _).2 (plain (fun _ => .con j)) (fun _ _ => rfl)
  | app f t ih iu => exact ih e h _ (iu e h)
  | lam _ ih =>
    intro x q
    rw [value_lam]
    apply ih
    intro _ j
    cases j with
    | vz => exact q
    | vs j => exact h j

theorem size_nf (t : Tm Γ a) :
    (down a (value false (names false) t)).1.size + 1 = heads (nf t) :=
  (size_view _).1 _ (size_term t _ (fun i =>
    (size_view _).2 (plain (fun _ => .var i.level)) (fun _ _ => rfl)))
    ⟨fun _ _ => .con 0,fun _ => id⟩ Γ.length

def costOf (c : Code) := ceiling (heads c - 1)

theorem score_nf (t : Tm Γ a) :
    (down a (value false (names false) t)).1.score ≤ costOf (nf t) := by
  unfold costOf
  rw [← size_nf,Nat.add_sub_cancel]
  exact Shape.score_high _

end Matching.Callback
