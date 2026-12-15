import CallbackFinite

namespace Matching.Callback

/-- Pointwise abstraction in the product interpretation. -/
def make (f : Cell → Cell) : Unary :=
  ⟨fun u => (f ⟨u,fun _ _ => .con 0⟩).1,fun s x => (f ⟨.name,fun _ => x⟩).2 s⟩

theorem make_run (f : Unary) : make (fun x => run f x) = f := rfl

def follow (r : Row m) (j : Fin m) : Word m → (Cell → Cell) → Cell → Cell
  | [], g, x => g x
  | p :: w, g, x => ask (r p) (make fun y => follow r j w g (if p = j then y else x))

variable {i d m : Nat} {s w a b : Word m} {p j : Fin m} {r : Row m}

theorem follow_const (r : Row m) (j : Fin m) (w : Word m) (z x : Cell) :
    follow r j w (fun _ => z) x = along r w z := by
  induction w generalizing x with
  | nil => rfl
  | cons _ _ ih =>
    simp only [follow,ih]
    rfl

theorem follow_skip (h : j ∉ a) (b : Word m) (g : Cell → Cell) (x : Cell) :
    follow r j (a ++ b) g x = along r a (follow r j b g x) := by
  induction a with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨e,u⟩ := not_or.mp (mt List.mem_cons.mpr h)
    rw [List.cons_append,follow]
    simp only [ite_eq_right (Ne.symm e),ih u]; rfl

theorem follow_back (r : Row m) (u : j ∉ a) (v : j ∉ b) (x : Cell) :
    follow r j (a ++ j :: b) id x = pivot r a j b := by
  have q (y : Cell) : follow r j b id y = along r b y := by
    simpa only [List.append_nil,follow,id_eq] using follow_skip (r := r) v [] id y
  rw [follow_skip u,follow]
  simp only [q]
  rfl

theorem follow_stop (h : Full i d r) (n : ¬Open d r w)
    (j : Fin m) (g : Cell → Cell) (x : Cell) :
    follow r j w g x = along r w muted := by
  induction w generalizing x with
  | nil => exact False.elim (n (empty_open _ _))
  | cons p w ih =>
    rw [follow,cons,context_run]
    by_cases l : Live d (context (r p))
    · have v : ¬ Open d r w := fun q => n (open_cons.mpr ⟨l,q⟩)
      simp only [ih v]; rfl
    · exact ignores (h _) (Nat.le_refl _) l _ _

end Matching.Callback
