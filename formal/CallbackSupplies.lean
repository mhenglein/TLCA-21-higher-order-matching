import CallbackPrefix

namespace Matching.Callback

def Returns (r : Row m) (j p : Fin m) (w : Word m) (x : Cell) :=
  (j = p → First r p w x) ∧ (j ≠ p → x = along r (thin [] w) (line (r p)))

variable {i d m : Nat} {R : Rows m} {r : Row m} {a b w : Word m} {p j : Fin m}
  {x : Cell}

theorem Changes.other (h : Changes i d j R) (u : Open d (R none) a)
    (l : Live d (context (R none p))) (v : Open d (R none) b)
    (n : j ≠ p) (k : Returns (R none) j p (a ++ p :: b) x)
    (g : x ≠ pivot (R none) a p b) : Slack (fun t => pivot (R t) a p b) := by
  refine h.saved (w := a ++ p :: b) ?_ ?_
  · intro t e
    have y : Agree (R (some t)) (R none) b :=
      fun _ m => e.right _ (List.mem_cons_of_mem _ m)
    rw [pivot,pivot,e.left.along,h.others _ _ (Ne.symm n),y.chain]
  · apply Classical.byContradiction
    intro e
    exact g ((k.2 n).trans (Callback.other (h.full none) u l v n (Nat.le_of_not_lt e)))

theorem first_budget (h : Full i d r) (u : Open d r a)
    (l : Live d (context (r p))) (v : Open d r b)
    (z : (body d (chain r b)).size = 0)
    (k : First r p (a ++ p :: b) x) (f : x ≠ pivot r a p b) :
    toll d r (a ++ b) p + (line (r p)).1.score < (pivot r a p b).1.score := by
  by_cases e : fare d r (a ++ b) p = 0
  · rw [toll_zero e,Nat.zero_add]
    exact Shape.score_lt (earlier h u l v z k f)
  unfold fare at e
  split at e
  · next q =>
    rw [toll,ite_eq_left q]
    have s := sum_body h v
    have p' := sum_member (d := d) (r := r) q
    rw [sum_append] at p'
    have t := pivot_cost h u l v
    have pos : 0 < (body d (context (r p))).size := Nat.pos_of_ne_zero e
    have le : (body d (context (r p))).size ≤ sum d r a := by
      unfold weight at p'; omega
    have y := weight_line (h p)
    unfold weight at y
    exact Shape.split_positive (by omega) pos (by omega)
  · exact False.elim (e rfl)

theorem Changes.first (h : Changes i d p R) (u : Open d (R none) a)
    (l : Live d (context (R none p))) (v : Open d (R none) b)
    (z : (body d (chain (R none) b)).size = 0)
    (k : First (R none) p (a ++ p :: b) x)
    (f : x ≠ pivot (R none) a p b) : Slack (fun t => pivot (R t) a p b) := by
  obtain ⟨L,b₁,e⟩ := h.cost (a ++ b)
  obtain ⟨N,b₂,s⟩ := h.selected.three.straight
  have t : N.length ≤ (line (R none p)).1.score := b₂
  have q := first_budget (h.full none) u l v z k f
  refine ⟨L ++ N,?_,?_⟩
  · simp only [List.length_append]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add b₁ t) q
  · intro j g
    have a' := e j (fun m => g (List.mem_append_left _ m))
    have b' := s j (fun m => g (List.mem_append_right _ m))
    have eq : chain (R none) b = identity :=
      live_id ((h.full none).chain b) (Nat.le_refl d) (v.live (h.full none)) z
    dsimp only
    rw [pivot,pivot,a'.left.along,a'.right.chain,eq]
    exact congrArg (along _ _) b'

theorem Changes.turn (h : Changes i d j R) (c : FreshRow i (R none))
    (o : Open d (R none) (a ++ p :: b))
    (k : Returns (R none) j p (a ++ p :: b) x)
    (f : x ≠ pivot (R none) a p b) : Slack (fun t => pivot (R t) a p b) := by
  obtain ⟨u,g⟩ := open_append.mp o
  obtain ⟨l,v⟩ := open_cons.mp g
  by_cases n : j = p
  · subst j
    by_cases z : (body d (chain (R none) b)).size = 0
    · exact h.first u l v z (k.1 rfl) f
    · obtain ⟨L,b',e⟩ := h.selected.of_fresh
      have q := later (h.full none) c u l v (Nat.pos_of_ne_zero z) (k.1 rfl) f
      refine ⟨L,Nat.lt_of_le_of_lt b' q,?_⟩
      intro j t
      have y : R (some j) = R none := by
        funext y
        by_cases m : y = p
        · subst y; exact e j t
        · exact h.others _ _ m
      exact congrArg (fun r => pivot r a p b) y
  · exact h.other u l v n k f

end Matching.Callback
