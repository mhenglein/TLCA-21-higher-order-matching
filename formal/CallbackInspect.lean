import CallbackSupplies

/-! When any callback ignores its unary argument it cuts off
the remaining computation. Retain the first such callback. -/
namespace Matching.Callback

variable {i d m : Nat} {R : Rows m} {r s : Row m} {a b w : Word m} {p j : Fin m}
  {x : Cell} {F : Measure}

theorem closed_split (n : ¬Open d r w) :
    ∃ a p b, w = a ++ p :: b ∧ Open d r a ∧ ¬ Live d (context (r p)) := by
  induction w with
  | nil => exact False.elim (n (empty_open _ _))
  | cons j w ih =>
    by_cases h : Live d (context (r j))
    · obtain ⟨a,p,b,e,z,t⟩ := ih (fun l => n (open_cons.mpr ⟨h,l⟩))
      exact ⟨j :: a,p,b,by rw [e]; rfl,open_cons.mpr ⟨h,z⟩,t⟩
    · exact ⟨[],j,w,rfl,empty_open _ _,h⟩

theorem blocked (l : ¬Live d (context (r p))) : ¬Open d r (a ++ p :: b) :=
  fun h => l (open_cons.mp (open_append.mp h).2).1

theorem cut (h : Full i d r) (l : ¬Live d (context (r p))) (x : Cell) :
    along r (a ++ p :: b) x = along r a (run (context (r p)) (dot d)) := by
  rw [along_append,cons,fixed_reset (context_real (h _)) (Nat.le_refl _) l]
  rfl

theorem cut_price (h : Full i d r) (o : Open d r a) (l : ¬Live d (context (r p))) (x : Cell) :
    sum d r (a ++ [p]) ≤ (along r (a ++ p :: b) x).1.size := by
  rw [cut h l,sum_append,sum_cons]
  exact Nat.le_trans (Nat.le_of_eq (congrArg (sum d r a + ·) (Nat.add_zero (weight d (r p)))))
    (sum_lower h o (run (context (r p)) (dot d)))

theorem cut_result (h : Full i d r) (o : Open d r a) (l : ¬Live d (context (r p)))
    (le : (along r (a ++ p :: b) muted).1.size ≤ fare d r (a ++ [p]) j) :
    along r (thin [] (a ++ p :: b)) muted = along r (a ++ p :: b) muted := by
  have e := light_fare (Nat.le_trans (cut_price h o l muted) le)
  have t : Light d r a := by
    intro k v g
    have := e _ (List.mem_append_left _ v) g
    rw [sum_append] at this; omega
  have n : p ∉ (thin [] a).reverse ++ [] := by
    intro m
    rw [List.append_nil] at m
    exact l (o _ (thin_mem.mp (List.mem_reverse.mp m)).1)
  rw [thin_join,thin,ite_eq_right n,cut h l,cut h l,along,along,start_thin h o t]

theorem Changes.stop (h : Changes i d j R) (n : ¬Open d (R none) w)
    (z : ∀ k, ¬Open d (R k) w → F k = along (R k) w muted)
    (f : along (R none) (thin [] w) muted ≠ F none) : Slack F := by
  obtain ⟨a,p,b,rfl,u,l⟩ := closed_split n
  refine h.saved (w := a ++ [p]) ?_ ?_
  · intro k t
    have eq := t.right _ List.mem_cons_self
    have v : ¬Live d (context (R (some k) p)) := eq ▸ l
    rw [z _ (blocked v),z _ n,cut (h.full _) v,cut (h.full _) l,t.left.along,eq]
  · rw [z _ n]
    apply Classical.byContradiction
    intro g
    exact f ((cut_result (h.full _) u l (Nat.le_of_not_lt g)).trans (z none n).symm)

end Matching.Callback
