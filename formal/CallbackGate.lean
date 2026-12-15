import CallbackVisit

/-! A bounded replacement program for an operator on m callbacks.
Its only additional inputs are operators on ground arguments. -/
namespace Matching.Callback

def answer (r : Row m) (j : Fin m) (x : Cell) : Vector m :=
  fun p => if p = j then x else line (r p)

def sweep (G : Gates m) (r : Row m) (j : Fin m) : Nat → Word m → Cell → Cell
  | 0, s, x => G s (answer r j x)
  | n+1, s, x => G s fun p =>
    if p ∈ s then answer r j x p
    else ask (r p) (make fun y => sweep G r j n (p :: s) (if p = j then y else x))

def short (G : Gates m) (r : Row m) (j : Fin m) :=
  sweep G r j m [] (line (r j))

variable {i d m n : Nat} {s w a b : Word m} {p j : Fin m}
  {r : Row m} {y : Host m} {G : Gates m}

theorem sweep_step (v : Visits w y) (e : thin s w = p :: a)
    (r : Row m) (j : Fin m) (n : Nat) (x : Cell) :
    sweep (gates y) r j (n+1) s x =
      ask (r p) (make fun z => sweep (gates y) r j n (p :: s) (if p = j then z else x)) := by
  have u : p ∈ thin s w := e ▸ List.mem_cons_self
  rw [sweep,v _ _ _ _ e]
  exact ite_eq_right (thin_mem.mp u).2

theorem sweeping (v : Visits w y) (r : Row m) (j : Fin m)
    (e : thin s w = a) (l : a.length ≤ n) (x : Cell) :
    sweep (gates y) r j n s x =
      follow r j a (sweep (gates y) r j (n - a.length) (a.reverse ++ s)) x := by
  induction a generalizing n s x with
  | nil => simp [follow]
  | cons p a ih =>
    cases n with
    | zero => cases l
    | succ n =>
      rw [sweep_step v e,follow]
      simp only [ih (thin_skip e) (Nat.le_of_succ_le_succ l),List.length_cons,
        List.reverse_cons,List.append_assoc,List.singleton_append,Nat.succ_sub_succ_eq_sub]

def endState (G : Gates m) (r : Row m) (j : Fin m) (w : Word m) :=
  sweep G r j (m - (thin [] w).length) (thin [] w).reverse

theorem short_eq (v : Visits w y) (r : Row m) (j : Fin m) :
    short (gates y) r j =
      follow r j (thin [] w) (endState (gates y) r j w) (line (r j)) := by
  simpa only [short,endState,List.append_nil] using
    sweeping v r j rfl (thin_length [] w) (line (r j))

theorem state_const {z : Cell} (h : ∀ s, Covered s w → ∀ x, G s x = z)
    (r : Row m) (j : Fin m) : endState G r j w = fun _ => z := by
  have u : Covered (thin [] w).reverse w := by simpa using thin_add (s := []) (w := w) rfl
  funext x
  unfold endState
  cases m - (thin [] w).length <;> rw [sweep,h _ u]

theorem state_var (h : ∀ s, Covered s w → ∀ x, G s x = x p) (t : p ∈ w)
    (r : Row m) (j : Fin m) : endState G r j w = fun x => answer r j x p := by
  have u : Covered (thin [] w).reverse w := by simpa using thin_add (s := []) (w := w) rfl
  funext x
  unfold endState
  cases m - (thin [] w).length
  · rw [sweep,h _ u]
  · rw [sweep,h _ u]
    exact ite_eq_left (u t)

theorem short_const {z : Cell} (v : Visits w y) (h : ∀ s, Covered s w → ∀ x, gates y s x = z)
    (r : Row m) (j : Fin m) : short (gates y) r j = along r (thin [] w) z := by
  rw [short_eq v,state_const h,follow_const]

theorem short_return (v : Visits w y) (h : ∀ s, Covered s w → ∀ x, gates y s x = x p)
    (t : p ∈ w) (r : Row m) (j : Fin m) : Returns r j p w (short (gates y) r j) := by
  rw [short_eq v,state_var h t]
  constructor
  · rintro rfl a b rfl e
    rw [thin_at _ _ e]
    simp only [answer]
    exact follow_back _ (fun h => e (thin_mem.mp h).1)
      (fun h => (thin_mem.mp h).2 List.mem_cons_self) _
  · intro n
    simp only [answer,ite_eq_right (Ne.symm n)]
    exact follow_const _ _ _ _ _

theorem short_stop (v : Visits w y) (h : Full i d r) (e : ¬Open d r w) (j : Fin m) :
    short (gates y) r j = along r (thin [] w) muted := by
  rw [short_eq v,follow_stop h (thin_stop e)]

end Matching.Callback
