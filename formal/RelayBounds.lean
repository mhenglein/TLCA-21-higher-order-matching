import RelayOpen

/-! Feed all unary inputs at once. Each comparison at the callback
type propagates to the final ground result. -/
namespace Matching.Relay

open Profile (Callback)
open Star (U)

def supply {D : Nat → Type} (i : Nat) :
    (k : Nat) → Val D (Callback i k) → (Nat → Val D (U i)) → D i
  | 0, w, _ => w
  | k+1, w, g => supply i k (w (g 0)) (fun j => g (j+1))

def feed (i k : Nat) (w : Point (Callback i k)) (g : Nat → Point (U i)) : Cell :=
  ⟨supply i k w.1 (fun j => (g j).1),supply i k w.2 (fun j => (g j).2)⟩

def once (i k : Nat) (w : Point (Callback i k)) := feed i k w (fun _ => Id i)

variable {R : Rule} {i k : Nat} {u w : Point (Callback i k)}
    {f g : Nat → Point (U i)} {v : Image (Callback i k)}

theorem feed_rel (h : Rel R (Callback i k) u w)
    (p : ∀ j, Rel R (U i) (f j) (g j)) : R (feed i k u f) (feed i k w g) := by
  induction k generalizing f g with
  | zero => exact h
  | succ k ih =>
    exact ih (h _ _ (p 0)) (f := fun j => f (j+1)) (g := fun j => g (j+1))
      (fun j => p (j+1))

theorem once_rel (h : Rel R (Callback i k) u w) :
    R (once i k u) (once i k w) := feed_rel h (fun _ _ _ r => r)

theorem once_wash (h : Real (Callback i k) v) (p : Paint) (l : Path) :
    wash (once i k (v (mark l ∘ p))) = once i k (v p) :=
  once_rel (h.wash p l)

theorem once_stamp (h : Real (Callback i k) v) (p : Paint) (l : Path) :
    Stamped l (once i k (v (mark l ∘ p))) (once i k (v p)) :=
  once_rel (h.stamp p l)

theorem compare_feeds (h : Real (Callback i k) v) (p : Paint)
    {U : Ink → Prop} {A : Cell → Prop}
    (s : ∀ j, Sends U A (g j)) :
    Root U A (feed i k (v p) g) (once i k (v p)) ∧
    Change U A (feed i k (v p) g) (once i k (v p)) := by
  refine ⟨feed_rel (Root.same _ _ h p) (fun j => (s j).1),?_⟩
  exact feed_rel (h.check p p (change_view U A) (fun _ _ => .inl rfl)
    (fun _ _ _ _ => .inl rfl)) (fun j => (s j).2)

end Matching.Relay
