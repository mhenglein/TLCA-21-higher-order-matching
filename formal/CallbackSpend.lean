import CallbackBalance

namespace Matching.Callback

variable {m n i d : Nat} {R : Rows m} {r : Row m} {j : Fin m}
  {T : Scene m n Cell} {x : Vector n} {F : Measure}

theorem cold_along (c : FreshRow i r) (w : Word m) :
    wash (along r w muted) = along r w muted :=
  (c.chain w).apply (show Cold (O i) muted from rfl)

theorem Changes.leaf (h : Changes i d j R) (w : Word m) (z : Cell)
    (f : short (gates (fun r => along r w z)) (R none) j ≠ along (R none) w z) :
    Slack (fun k => along (R k) w z) := by
  rw [short_leaf] at f
  by_cases o : Open d (R none) w
  · exact h.direct w z f o
  · refine h.stop (w := w) o (fun k e => stopped (h.full _) e _ _) ?_
    rw [stopped (h.full _) (thin_stop o) muted z]
    exact f

theorem Changes.back (h : Changes i d j R) (c : FreshRow i (R none))
    (a : Word m) (p : Fin m) (b : Word m)
    (f : short (gates (fun r => pivot r a p b)) (R none) j ≠ pivot (R none) a p b) :
    Slack (fun k => pivot (R k) a p b) := by
  by_cases o : Open d (R none) (a ++ p :: b)
  · exact h.turn c o (short_pivot _ _ _ _ _) f
  · rw [short_stop (gate_pivot _ _ _) (h.full _) o] at f
    exact h.stop o (fun _ e => pause (h.full _) e _) f

theorem Track.spend (a : Track i T) (h : Changes i d j R) (c : ∀ k, FreshRow i (R k))
    (mir : Mirrors (fun k => T true (R k) x) (fun k => T false (R k) x))
    (f : short (gates (fun r => T false r x)) (R none) j ≠ T false (R none) x) :
    (T true (R none) x).1.lit = true ∨ Slack (fun k => T false (R k) x) := by
  cases a with
  | leaf w z q =>
    simp only [q] at f ⊢
    exact .inr (h.leaf _ _ f)
  | localAt w p q =>
    simp only [q] at f ⊢
    exact .inr (h.leaf _ _ f)
  | turn u p v q =>
    simp only [q] at f ⊢
    exact .inr (h.back (c none) _ _ _ f)
  | rigid w v q =>
    by_cases o : Open d (R none) w
    · exact .inl ((q _ _ (h.full _) x).1 o)
    · rw [short_stop (v x) (h.full _) o] at f
      apply Or.inr
      refine h.stop o ?_ f
      intro k e
      have e' : wash (T true (R k) x) = T false (R k) x := mir k
      rw [← e',(q _ _ (h.full _) x).2 e,cold_along (c _)]

theorem Track.edit (a : Track i T) (h : Changes i d j R) (c : ∀ k, FreshRow i (R k))
    (mir : Mirrors (fun k => T true (R k) x) (fun k => T false (R k) x))
    (paid : Paid (fun k => T true (R k) x)) (l : Nat)
    (old : F none = T false (R none) x)
    (keep : ∀ k, k ≠ l → F (some k) = T false (R (some k)) x)
    (one : F (some l) = short (gates (fun r => T false r x)) (R none) j) :
    Paid F := by
  apply pay_tag mir paid l F keep old
  rw [one]
  exact a.spend h c mir

end Matching.Callback
