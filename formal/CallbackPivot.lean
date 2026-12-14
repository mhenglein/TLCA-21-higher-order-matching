import CallbackCopies

namespace Matching.Callback

def pivot (r : Row m) (a : Word m) (p : Fin m) (b : Word m) :=
  along r a (ask (r p) (chain r b))

def First (r : Row m) (p : Fin m) (w : Word m) (x : Cell) :=
  ∀ a b, w = a ++ p :: b → p ∉ a →
    x = pivot r (thin [] a) p (thin (p :: (thin [] a).reverse) b)

variable {i d m : Nat} {r : Row m} {w s a b : Word m} {p : Fin m} {x : Cell}

theorem pause (h : Full i d r) (e : ¬Open d r (a ++ p :: b)) (x : Cell) :
    pivot r a p b = along r (a ++ p :: b) x := by
  rw [pivot,along_append,cons,context_run]
  by_cases z : Open d r a
  · by_cases l : Live d (context (r p))
    · have g : ¬Open d r b := fun u => e (open_append.mpr ⟨z,open_cons.mpr ⟨l,u⟩⟩)
      rw [stop_chain h g x]
    · rw [ignores (h p) (Nat.le_refl _) l (chain r b) (reset _)]
  · exact stopped h z _ _

theorem pivot_cost (h : Full i d r) (u : Open d r a)
    (l : Live d (context (r p))) (v : Open d r b) :
    sum d r a + ((line (r p)).1.size + (body d (chain r b)).size) ≤ (pivot r a p b).1.size :=
  Nat.le_trans (Nat.add_le_add_left (pivot_lower (h p) l (h.chain b) (v.live h)) _)
    (sum_lower h u _)

theorem pivot_cost_all (h : Full i d r) (u : Open d r a)
    (l : Live d (context (r p))) (v : Open d r b) :
    sum d r (a ++ p :: b) ≤ (pivot r a p b).1.size := by
  rw [sum_append,sum_cons]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (weight_line (h _)) (sum_body h v)) _)
    (pivot_cost h u l v)

theorem pivot_copies (h : Full i d r) (u : Open d r a)
    (l : Live d (context (r p))) (v : Open d r b) (z : 0 < (body d (chain r b)).size) :
    sum d r a + ((trace d (r p)).size + (body d (chain r b)).size) ≤
      (pivot r a p b).1.size + 1 := by
  have k := sum_lower h u (ask (r p) (chain r b))
  have e : (trace d (r p)).size + (body d (chain r b)).size ≤
      (ask (r p) (chain r b)).1.size + 1 := by
    rw [ask_body (h p) (Nat.le_refl d) (h.chain _) (Nat.le_refl d)]
    exact Shape.act_live ⟨v.live h,z⟩ (named (h p) l)
  unfold pivot
  omega

theorem First.left (r0 : First r p (a ++ p :: b) x)
    (h : Full i d r) (u : Open d r a) (v : Open d r b)
    (na : p ∉ a) (za : sum d r a = 0) (zb : sum d r b ≤ 1)
    (ok : p ∈ b → weight d (r p) = 0) : x = pivot r a p b := by
  have f : Aligned d r (p :: (thin [] a).reverse) b := by
    intro j t l
    rcases List.mem_cons.mp l with rfl | l
    · exact ok t
    · have e := sum_member (d := d) (r := r) (thin_mem.mp (List.mem_reverse.mp l)).1
      omega
  rw [r0 _ _ rfl na,pivot,pivot,along,along,start_thin h u (light_small (by omega)),
    light_thin h v (light_small zb) f]

theorem First.matching (r0 : First r p (a ++ p :: b) x)
    (h : Full i d r) (u : Open d r a)
    (l : Live d (context (r p))) (v : Open d r b)
    (za : sum d r a = 0) (zb : sum d r b ≤ 1)
    (ok : p ∈ b → weight d (r p) = 0) : x = pivot r a p b := by
  by_cases n : p ∈ a
  · obtain ⟨c,t,rfl,nc⟩ := List.eq_append_cons_of_mem n
    rw [List.append_assoc,List.cons_append] at r0
    rw [sum_append,sum_cons] at za
    obtain ⟨e,g⟩ := open_append.mp u
    obtain ⟨_,v'⟩ := open_cons.mp g
    have g' := open_append.mpr ⟨v',open_cons.mpr ⟨l,v⟩⟩
    rw [r0.left h e g' nc (by omega) (by rw [sum_append,sum_cons]; omega) (by intros; omega)]
    simp only [pivot,along,no_cost h e (by omega),no_cost h u (by rw [sum_append,sum_cons]; omega),
      chain_append t,no_cost h v' (by omega),chain,
      live_id (context_real (h p)) (Nat.le_refl d) l (show weight d (r p) = 0 by omega)]
    rfl
  · exact r0.left h u v n za zb ok

end Matching.Callback
