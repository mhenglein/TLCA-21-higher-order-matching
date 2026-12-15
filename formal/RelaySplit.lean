import RelaySafe

/-! We may assign the copies of the callback different paints. The
families of unary functions built by subplans remain safe. -/
namespace Matching.Relay

open Profile (Callback Mask)
open Star (U)

variable {i k : Nat}

theorem safe_feed {w : Family (Callback i k)} (h : Safe (Callback i k) w)
    (u : Nat → Family (U i)) (q : ∀ j, Safe (U i) (u j)) :
    Safe (.atom i) (fun m p => feed i k (w m p) (fun j => u j m p)) := by
  induction k generalizing u with
  | zero => exact h
  | succ k ih =>
    exact ih (h.use (q 0)) (fun j => u (j+1)) (fun j => q (j+1))

theorem safe_once {w : Family (Callback i k)} (h : Safe (Callback i k) w) :
    Safe (.atom i) (fun m p => once i k (w m p)) :=
  safe_feed h (fun _ _ _ => Id i) (fun _ =>
    ⟨fun _ _ _ _ _ _ _ _ h => h,fun _ _ _ h => h⟩)

def calls (w : Path → Family (Callback i k)) (m : Mask) (p : Paint) : Calls i k :=
  fun l => w l m p

def state (e : Nat → Family (.atom i)) (m : Mask) (p : Paint) : Nat → Cell := fun j => e j m p

def input (w : Path → Family (Callback i k)) (t : Plan) (l : Path) (d : Nat)
    (e : Nat → Family (.atom i)) : Family (U i) :=
  fun m p => branch (calls w m p) t l d (state e m p)

theorem app_input (w : Path → Family (Callback i k)) (t : Plan) (l : Path) (d : Nat)
    (e : Nat → Family (.atom i)) (s : Paint) (x : Family (.atom i)) :
    (fun m => use (paint (input w t l d e m) s) (x m)) =
      (fun m p => visit (calls (fun j r => paint (w j r) s) m p) t l (d+1)
        (state (put (fun j r => paint (e j r) s) d x) m p)) := by
  funext m p
  have z : state (put (fun j r => paint (e j r) s) d x) m p =
      put (state e m (p ∘ s)) d (x m p) := by
    funext j
    by_cases h : j = d <;> simp [state,put,h,paint] <;> rfl
  rw [z]
  exact at_branch _ _ _ _ _ _

theorem safe_visit (t : Plan) (w : Path → Family (Callback i k)) (l : Path) (d : Nat)
    (e : Nat → Family (.atom i)) (hw : ∀ j, Safe (Callback i k) (w j))
    (he : ∀ j, Safe (.atom i) (e j)) :
    Safe (.atom i) (fun m p => visit (calls w m p) t l d (state e m p)) := by
  induction t generalizing w e l d with
  | dead => exact Safe.blank (.atom i)
  | param j => exact he j
  | call b ih =>
    simp only [at_call]
    apply safe_feed (hw l) (fun j => input w (b j) (child l j) d e)
    intro j
    constructor
    · intro m
      exact branch_real (fun a => w a m) (fun a => (hw a).1 m) _ _ _ (fun a => e a m)
        (fun a => (he a).1 m)
    · intro s x r h
      rw [app_input]
      refine (ih j _ _ _ _ (fun a => (hw a).paint s) ?_).2
      intro a
      by_cases y : a = d
      · rw [put,ite_eq_left y]
        exact ⟨r,h⟩
      · rw [put,ite_eq_right y]
        exact (he a).paint s

theorem copies_good {w : Family (Callback i k)} (h : Safe (Callback i k) w)
    (p : Paint) (t : Plan) :
    GoodAt (fun m => visit (copies (w m) p) t [] 0 clearEnv) :=
  (safe_visit t (fun l m => paint (w m) (mark l ∘ p)) [] 0 (fun _ _ _ => hole)
    (fun _ => h.paint _) (fun _ => Safe.blank _)).2 id

end Matching.Relay
