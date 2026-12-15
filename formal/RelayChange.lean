import RelayProtect

/-! There are two switches per depth. If the first is on, use
the real argument. Otherwise the second chooses between the
erased argument and the default. -/
namespace Matching.Relay

open Profile (Mask Action Labels Keeps full enable)

variable {Γ Δ : Ctx} {a : Ty}

def entry (m n : Mask) (d : Nat) : {a : Ty} → Action a → Tm Δ a → Image a
  | _, .keep, t => inkTerm t
  | _, .drop _ _, t => if m d then inkTerm t else swap d t n

def board (p : Labels Γ) (σ : Sub Γ Δ) (m n : Mask) : Deck Γ :=
  fun x d => entry m n d (p x) (σ x)

def body (p : Labels Γ) (σ : Sub Γ Δ) (t : Tm Γ a) (m n : Mask) : Point a :=
  run symbols (board p σ m n) 0 t id

theorem first_entry (d : Nat) (w : Action a) (t : Tm Γ a) :
    Protect a (fun m => (entry m full d w t id).1) := by
  cases w with
  | keep =>
    exact protect_act t (fun _ b j => (symbols b j id).1) (fun _ {_} i k => (names i k id).1) 0
      (fun b _ => (protect_view b).2 _ (unchanged _)) (fun _ _ => (protect_view _).2 _ (unchanged _))
  | drop i k =>
    have eq : (fun m => (entry m full d (.drop i k) t id).1) =
        (fun m => if m d then (inkTerm t id).1 else (strip t).1) := by
      funext m
      rw [entry]
      cases m d <;> rfl
    rw [eq]
    exact protect_term _ _

theorem first (p : Labels Γ) (σ : Sub Γ Δ) (t : Tm Γ a) :
    Protect a (fun m => (body p σ t m full).1) :=
  protect_act t (fun _ b j => (symbols b j id).1)
    (fun m {_} i k => (board p σ m full i k id).1) 0
    (fun b _ => (protect_view b).2 _ (unchanged _))
    (fun x k => first_entry k (p x) (σ x))

theorem second_entry (m : Mask) (d : Nat) (w : Action a) (t : Tm Γ a) :
    Safe a (fun n => entry m n d w t) := by
  cases w with
  | keep => exact ink_safe t
  | drop i k =>
    simp only [entry]
    split
    · exact ink_safe _
    · exact swap_safe _ _

theorem second (p : Labels Γ) (σ : Sub Γ Δ) (t : Tm Γ a) (m : Mask) :
    Safe a (fun n => run symbols (board p σ m n) 0 t) :=
  safe_run t (fun _ => symbols) (board p σ m) 0 Safe.symbol
    (fun x d => second_entry m d (p x) (σ x))

theorem self (u : Image a) (h : Real a u) : Rel Below a (u id) (u id) :=
  h.check _ _ below (fun _ _ => rfl) (fun _ _ _ _ => rfl)

theorem lowest (a : Ty) (v : Point a) : Rel Below a (emptyPoint a) v := by
  induction a with
  | atom => exact fun _ h => nomatch h
  | arr _ _ _ ih => exact fun _ _ _ => ih _

theorem restore (t : Tm Γ a) : Rel Below a (strip t) (inkTerm t id) := by
  have h := congrFun (stripped_run t) id
  rw [← h]
  exact along (C := on blanks id) (D := on symbols id) (fun _ _ => lowest _ _) t
    (atInk (fun _ _ _ => emptyPoint _) id) (atInk names id) 0 (fun _ _ => lowest _ _)

abbrev Extends (m n : Mask) := ∀ d, m d = true → n d = true

theorem restore_entry {m n : Mask} (h : Extends m n) (d : Nat) (w : Action a) (t : Tm Γ a) :
    Rel Below a (entry m n d w t id) (entry n n d w t id) := by
  cases w with
  | keep => exact self _ ((ink_safe t).1 full)
  | drop i k =>
    rw [entry,entry]
    by_cases b : m d = true
    · rw [ite_eq_left b,ite_eq_left (h _ b)]
      exact self _ ((ink_safe t).1 full)
    · rw [ite_eq_right b]
      split
      · next r => simp only [swap,r,ite_true]; exact restore t
      · exact self _ ((swap_safe d t).1 n)

theorem restore_body (p : Labels Γ) (σ : Sub Γ Δ) (t : Tm Γ a)
    {m n : Mask} (h : Extends m n) : Rel Below a (body p σ t m n) (body p σ t n n) :=
  along (C := on symbols id) (D := on symbols id) (fun _ _ => self _ (named _ _)) t
    (atInk (board p σ m n) id) (atInk (board p σ n n) id) 0
    (fun x k => restore_entry h k (p x) (σ x))

end Matching.Relay
