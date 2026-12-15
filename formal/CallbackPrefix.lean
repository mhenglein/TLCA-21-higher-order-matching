import CallbackPattern

/-! Only the selected child changes along a path. Equal constant
probes at that child preserve every chain on the relevant prefix. -/
namespace Matching.Callback

abbrev Rows (m : Nat) := Mode → Row m

structure Changes (i d : Nat) (j : Fin m) (R : Rows m) : Prop where
  full : ∀ k, Full i d (R k)
  others : ∀ k p, p ≠ j → R k p = R none p
  selected : Tests i d (fun k => R k j)

def Agree (r s : Row m) (w : Word m) := ∀ p ∈ w, context (r p) = context (s p)

def toll (d : Nat) (r : Row m) (w : Word m) (j : Fin m) :=
  if j ∈ w then (body d (context (r j))).score else 0

def Slack (F : Measure) := ∃ L : List Nat, L.length < (F none).1.score ∧ Fixed L F

variable {i d m : Nat} {R : Rows m} {r s : Row m} {a b w : Word m} {p j : Fin m}
  {F : Measure} {n : Nat}

theorem Slack.of_lt (h : Sensitive n F) (p : n < (F none).1.score) : Slack F := by
  obtain ⟨L,l,e⟩ := h
  exact ⟨_,Nat.lt_of_le_of_lt l p,e⟩

theorem Agree.chain (h : Agree r s w) : Callback.chain r w = Callback.chain s w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [Callback.chain,Callback.chain,h _ List.mem_cons_self,
      ih (fun _ t => h _ (List.mem_cons_of_mem _ t))]

theorem Agree.along (h : Agree r s w) (x : Cell) :
    Callback.along r w x = Callback.along s w x := congrArg (fun f => run f x) h.chain

theorem Agree.left (h : Agree r s (a ++ b)) : Agree r s a :=
  fun _ t => h _ (List.mem_append_left _ t)

theorem Agree.right (h : Agree r s (a ++ b)) : Agree r s b :=
  fun _ t => h _ (List.mem_append_right _ t)

theorem toll_zero (e : fare d r w j = 0) : toll d r w j = 0 := by
  unfold toll fare at *
  split
  · next g => rw [ite_eq_left g] at e; exact Shape.score_zero e
  · rfl

theorem toll_lt {x : Shape} (p : fare d r w j < x.size) : toll d r w j < x.score := by
  unfold fare toll at *
  split
  · next g => rw [ite_eq_left g] at p; exact Shape.score_lt p
  · next g =>
    rw [ite_eq_right g] at p
    have u : Shape.name.score < x.score := Shape.score_lt p
    rw [Shape.score_zero (t := .name) rfl] at u
    exact u

theorem Changes.cost (h : Changes i d j R) (w : Word m) :
    ∃ l : List Nat, l.length ≤ toll d (R none) w j ∧ ∀ n, n ∉ l → Agree (R (some n)) (R none) w := by
  unfold toll
  split
  · obtain ⟨l,e,t⟩ := h.selected.waiting (Nat.le_refl d)
    refine ⟨l,e,?_⟩
    intro k x p _
    by_cases g : p = j
    · subst p
      exact identify (context_real (h.full _ _)) (context_real (h.full _ _))
        (Nat.le_refl d) (t k x)
    · rw [h.others _ p g]
  · next u =>
    refine ⟨[],Nat.zero_le _,?_⟩
    intro _ _ p v
    rw [h.others _ p (by rintro rfl; exact u v)]

theorem Changes.saved (h : Changes i d j R)
    (q : ∀ k, Agree (R (some k)) (R none) w → F (some k) = F none)
    (p : fare d (R none) w j < (F none).1.size) : Slack F := by
  obtain ⟨L,l,x⟩ := h.cost w
  exact ⟨L,Nat.lt_of_le_of_lt l (toll_lt p),fun k g => q k (x k g)⟩

theorem Changes.direct (h : Changes i d j R) (w : Word m) (x : Cell)
    (f : along (R none) (thin [] w) x ≠ along (R none) w x)
    (o : Open d (R none) w) : Slack (fun k => along (R k) w x) := by
  refine h.saved (w := w) (fun _ e => e.along x) ?_
  apply Classical.byContradiction
  intro g
  have l := sum_lower (h.full none) o x
  have z := start_thin (h.full none) o (light_fare (Nat.le_trans (Nat.le_add_right _ x.1.size)
    (Nat.le_trans l (Nat.le_of_not_lt g))))
  exact f (congrArg (fun q => run q x) z)

end Matching.Callback
