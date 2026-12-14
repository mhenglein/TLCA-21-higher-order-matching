import RelayLink

/-! A single plan represents an erased relay simultaneously on
arbitrary callbacks of both interpretations. -/
namespace Matching.Relay

open Profile (Callback)
open Star (U)

def front {X : Type} (x : X) (f : Nat → X) : Nat → X
  | 0 => x
  | n+1 => f n

abbrev Make := (Nat → Script → Script) → Script

def build (i : Nat) : (k : Nat) → Make → Val Scripts (Callback i k)
  | 0, f => f (fun _ => id)
  | k+1, f => fun x => build i k (fun g => f (front x g))

def node : Make := fun g d => .call (fun j => g j (fun _ => .param d) (d+1))

variable {α : Type} {i k : Nat} {b : α} {w : Val (Const α) (Callback i k)}

theorem curried (m : Nat) (f : Make) (v : Val (Const α) (Callback i m)) (r : World α)
    (p : ∀ s, After r s → ∀ x : Nat → Val Scripts (U i), ∀ y : Nat → Val (Const α) (U i),
      (∀ j, Link i k b w (U i) s (x j) (y j)) →
      Link i k b w (.atom i) s (f x) (supply i m v y)) :
    Link i k b w (Callback i m) r (build i m f) v := by
  induction m generalizing r f with
  | zero => exact p _ (stay _) (fun _ => id) (fun _ => id) (fun _ _ _ _ _ h => h)
  | succ m ih =>
    intro s h u a q
    apply ih (fun g => f (front u g)) (v a) s
    intro t ht x y e
    apply p t (h.trans ht) (front u x) (front a y)
    intro j
    cases j with
    | zero => exact later q ht
    | succ j => exact e j

theorem as_node (r : World α) : Link i k b w (Callback i k) r (build i k node) w := by
  apply curried
  intro s _ x y e t h l
  dsimp only [node]
  rw [play]
  congr 1
  funext j u
  exact e j _ (h.trans (grows t u)) _ _ (key t u) _ (stay _) (child l j)

variable {Γ : Ctx}

def stripped (t : Tm Γ (Profile.Relay i k)) : Plan :=
  eval (erased dead) (outside dead) t (build i k node) 0

theorem executes (t : Tm Γ (Profile.Relay i k)) (b : α)
    (v : Val (Const α) (Callback i k)) :
    play i k (fun _ => v) b (stripped t) [] 0 (fun _ => b) =
      eval (erased b) (outside b) t v := by
  let r : World α := ⟨0,fun _ => b⟩
  have h := erased_eval (i := i) (k := k) (w := v) (b := b) t r
    (outside dead) (outside b) (fun _ => zero_link _ _)
  exact h r (stay _) _ _ (as_node r) r (stay _) []

def strip {a : Ty} (t : Tm Γ a) : Point a :=
  ⟨eval (erased hole.1) (outside hole.1) t,eval (erased hole.2) (outside hole.2) t⟩

theorem represents (t : Tm Γ (Profile.Relay i k)) (v : Point (Callback i k)) :
    runOne i k v (stripped t) = applyAt (strip t) v :=
  Prod.ext (executes t _ v.1) (executes t _ v.2)

end Matching.Relay
