import GroupExtend

/-! The relation tested only against templates is closed under
application. The proof descends in the order of the input. -/
namespace Matching.Group

variable {P : Arena} {X : Type} {a b : Ty} {r : X → Obs P} {S : Rel X}

theorem carry (p : Sep P a) {v : X → D P a} (g : Good r S a v)
    (E : X → D P a → D P b)
    (inc : ∀ x y z, Le (r x) y z → Le (r x) (E x y) (E x z))
    (q : ∀ t, Template r S t → Good r S b (fun x => E x (t x))) :
    Good r S b (fun x => E x (v x)) := by
  induction b with
  | atom j =>
    intro eq
    exact p r S v g (fun x y => Hit (r x) (E x y))
      (fun x y z h => ground.mp (inc x y z h) eq) (fun t h => q t h eq)
  | arr b c _ ih =>
    intro u h
    exact ih (fun x y => ap (E x y) (u x))
      (fun x y z d => apply_le (inc x y z d) (refl _ _)) (fun t w => q t w u h)

theorem of_sep (p : Sep P a) : Applied P a := by
  intro X r S b f v u g
  exact carry p g (fun x y => ap (f x) y) (fun _ _ _ h => apply_le (refl _ _) h) u

theorem applied (P : Arena) (a : Ty) : Applied P a := by
  suffices ∀ n, ∀ t : Ty, t.order ≤ n → Applied P t from @this _ a (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro t h
    cases t <;> simp [Ty.order] at h
  | succ n ih =>
    intro t h
    exact of_sep (separate (fun b k => ih b (by omega)))

theorem separation (P : Arena) (a : Ty) : Sep P a :=
  separate (fun b _ => applied P b)

end Matching.Group
