import CallbackSum

/-! The order of the first visits to callback positions is relevant.
A zero-cost live position contributes the identity. -/
namespace Matching.Callback

def thin (s : Word m) : Word m → Word m
  | [] => []
  | j :: w => if j ∈ s then thin s w else j :: thin (j :: s) w

def Light (d : Nat) (r : Row m) (w : Word m) :=
  ∀ j ∈ w, 0 < weight d (r j) → sum d r w ≤ weight d (r j)

def Aligned (d : Nat) (r : Row m) (s w : Word m) :=
  ∀ j ∈ w, j ∈ s → weight d (r j) = 0

variable {i d m : Nat} {r : Row m} {w s a b : Word m} {p : Fin m}

theorem thin_mem : p ∈ thin s w ↔ p ∈ w ∧ p ∉ s := by
  induction w generalizing s with
  | nil => simp [thin]
  | cons j w ih =>
    rw [thin]
    split
    · next e =>
      rw [ih,List.mem_cons]
      exact ⟨fun h => ⟨.inr h.1,h.2⟩,
        fun h => ⟨h.1.resolve_left (by rintro rfl; exact h.2 e),h.2⟩⟩
    · next e =>
      simp only [List.mem_cons,ih,not_or]
      by_cases h : p = j
      · subst p; simp [e]
      · simp [h]

theorem thin_join (s a b : Word m) :
    thin s (a ++ b) = thin s a ++ thin ((thin s a).reverse ++ s) b := by
  induction a generalizing s with
  | nil => simp [thin]
  | cons j a ih =>
    simp only [List.cons_append,thin]
    split
    · exact ih _
    · simp [ih,List.reverse_cons]

theorem light_small (p : sum d r w ≤ 1) : Light d r w :=
  fun _ _ h => Nat.le_trans p h

theorem sum_punch (u : p ∈ w) (z : sum d r w ≤ weight d (r p)) :
    ∃ a b, w = a ++ p :: b ∧ sum d r a = 0 ∧ sum d r b = 0 := by
  obtain ⟨a,b,rfl,_⟩ := List.eq_append_cons_of_mem u
  rw [sum_append,sum_cons] at z
  exact ⟨a,b,rfl,by omega,by omega⟩

theorem light_single (u : p ∈ w) (z : sum d r w ≤ weight d (r p)) : Light d r w := by
  obtain ⟨a,b,rfl,l,g⟩ := sum_punch u z
  intro j t h
  rcases List.mem_append.mp t with t | t
  · have := sum_member (d := d) (r := r) t; omega
  · rcases List.mem_cons.mp t with rfl | v
    · exact z
    · have := sum_member (d := d) (r := r) v; omega

theorem no_cost (h : Full i d r) (l : Open d r w) (p : sum d r w = 0) :
    chain r w = identity := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    obtain ⟨u,v⟩ := open_cons.mp l
    rw [sum_cons] at p
    have z : weight d (r j) = 0 := by omega
    rw [chain,live_id (context_real (h _)) (Nat.le_refl _) u z,ih v (by omega)]
    rfl

theorem light_thin (h : Full i d r) (l : Open d r w) (p : Light d r w)
    (t : Aligned d r s w) : chain r (thin s w) = chain r w := by
  induction w generalizing s with
  | nil => rfl
  | cons j w ih =>
    obtain ⟨u,v⟩ := open_cons.mp l
    unfold Light at p
    rw [sum_cons] at p
    have next : Light d r w := fun k e g =>
      Nat.le_trans (Nat.le_add_left _ _) (p _ (List.mem_cons_of_mem _ e) g)
    have ok : Aligned d r s w := fun k e => t k (List.mem_cons_of_mem _ e)
    rw [thin,chain]
    split
    · next z =>
      rw [live_id (context_real (h _)) (Nat.le_refl _) u (t _ List.mem_cons_self z),ih v next ok]
      rfl
    · rw [chain,ih v next]
      intro k a b
      rcases List.mem_cons.mp b with rfl | g
      · have := sum_member (d := d) (r := r) a
        apply Classical.byContradiction
        intro e
        have := p _ List.mem_cons_self (Nat.pos_of_ne_zero e)
        omega
      · exact ok _ a g

theorem start_thin (h : Full i d r) (l : Open d r w) (p : Light d r w) :
    chain r (thin [] w) = chain r w :=
  light_thin h l p (by intro _ _ g; cases g)

end Matching.Callback
