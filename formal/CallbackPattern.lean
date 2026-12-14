import CallbackPivot

namespace Matching.Callback

def fare (d : Nat) (r : Row m) (w : Word m) (j : Fin m) :=
  if j ∈ w then weight d (r j) else 0

variable {i d m : Nat} {r : Row m} {a b w : Word m} {p j : Fin m} {x : Cell}

theorem fare_le (d : Nat) (r : Row m) (w : Word m) (j : Fin m) :
    fare d r w j ≤ sum d r w := by
  unfold fare
  split
  · apply sum_member; assumption
  · apply Nat.zero_le

theorem light_fare (e : sum d r w ≤ fare d r w j) : Light d r w := by
  unfold fare at e
  split at e
  · next h => exact light_single h e
  · exact light_small (by omega)

theorem other (h : Full i d r) (u : Open d r a)
    (l : Live d (context (r p))) (v : Open d r b)
    (n : j ≠ p) (le : (pivot r a p b).1.size ≤ fare d r (a ++ p :: b) j) :
    along r (thin [] (a ++ p :: b)) (line (r p)) = pivot r a p b := by
  have w := open_append.mpr ⟨u,open_cons.mpr ⟨l,v⟩⟩
  have t := light_fare (Nat.le_trans (pivot_cost_all h u l v) le)
  have q : fare d r (a ++ p :: b) j ≤ sum d r a + (body d (chain r b)).size := by
    unfold fare
    split
    · next e =>
      rcases List.mem_append.mp e with e | e
      · exact Nat.le_trans (sum_member e) (Nat.le_add_right _ _)
      · exact Nat.le_trans (sum_member ((List.mem_cons.mp e).resolve_left n))
          (Nat.le_trans (sum_body h v) (Nat.le_add_left _ _))
    · apply Nat.zero_le
  have k := pivot_cost h u l v
  have z : (line (r p)).1.size = 0 := by omega
  have z' : weight d (r p) = 0 := Nat.eq_zero_of_le_zero (z ▸ weight_line (h p))
  rw [along,start_thin h w t,← along,along_append,cons,
    live_id (context_real (h _)) (Nat.le_refl d) l z',pivot]
  by_cases g : 0 < (body d (chain r b)).size
  · have := pivot_copies h u l v g
    rw [once (h p) l (by omega) z (chain r b)]
    rfl
  · unfold along
    rw [live_id (h.chain b) (Nat.le_refl d) (v.live h) (by omega)]
    rfl

theorem earlier (h : Full i d r) (u : Open d r a)
    (l : Live d (context (r p))) (v : Open d r b)
    (z : (body d (chain r b)).size = 0)
    (k : First r p (a ++ p :: b) x) (f : x ≠ pivot r a p b) :
    (line (r p)).1.size < (pivot r a p b).1.size := by
  have e := pivot_cost h u l v
  have t := sum_body h v
  apply Classical.byContradiction
  intro g
  exact f (k.matching h u l v (by omega) (by omega) (by
    intro m; have := sum_member (d := d) (r := r) m; omega))

theorem later (h : Full i d r) (c : FreshRow i r) (u : Open d r a)
    (l : Live d (context (r p))) (v : Open d r b)
    (z : 0 < (body d (chain r b)).size)
    (k : First r p (a ++ p :: b) x) (f : x ≠ pivot r a p b) :
    (trace d (r p)).score < (pivot r a p b).1.score := by
  by_cases g : (trace d (r p)).size < (pivot r a p b).1.size
  · exact Shape.score_lt g
  have t := sum_body h v
  have e := pivot_copies h u l v z
  have s : sum d r a = 0 := by omega
  by_cases ok : p ∈ b → weight d (r p) = 0
  · exact False.elim (f (k.matching h u l v s (by omega) ok))
  have n : p ∈ b := Classical.byContradiction fun a => ok fun b => False.elim (a b)
  have pos : 0 < weight d (r p) := Nat.pos_of_ne_zero fun a => ok fun _ => a
  obtain ⟨w,y,rfl,q,y'⟩ := sum_punch n (d := d) (r := r) (by omega)
  obtain ⟨t',o⟩ := open_append.mp v
  have b' := (open_cons.mp o).2
  have r' : pivot r a p (w ++ p :: y) = ask (r p) (context (r p)) := by
    rw [pivot,along,no_cost h u s,chain_append,no_cost h t' q,chain,no_cost h b' y']
    rfl
  rw [r']
  exact self_strict (h p) (c p) ⟨l,pos⟩

end Matching.Callback
