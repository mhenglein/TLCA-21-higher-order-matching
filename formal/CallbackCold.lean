import CallbackDetect

/-! Mark the applications made by one external supply. Removing
that mark preserves the exact payload and all unary labels. -/
namespace Matching.Callback

def Shape.wash : Shape → Shape
  | .name => .name
  | .hole i => .hole i
  | .lam u => .lam u.wash
  | .app _ x y => .app false x.wash y.wash
  | .mark i x => .mark i x.wash

theorem Shape.washed (x : Shape) :
    x.wash.size = x.size ∧ x.wash.labels = x.labels ∧ x.wash.lit = false := by
  induction x <;> simp_all [wash,size,labels,lit]

theorem Shape.wash_score (x : Shape) : x.score + x.lit.toNat = x.wash.score := by
  have h := x.rebate_le
  unfold score ceiling
  unfold rebate at *
  rw [x.washed.1,x.washed.2.1,x.washed.2.2,Bool.toNat_false]
  omega

def wash (x : Cell) : Cell := (x.1.wash,x.2)
def Twin : (a : Ty) → Point a → Point a → Prop
  | .atom _, x, y => wash x = y
  | a ⇒ b, f, g => ∀ x y, Twin a x y → Twin b (ap f x) (ap g y)

def Cold (a : Ty) (x : Point a) := Twin a x x

variable {i d : Nat} {a b : Ty} {z : Cell} {x : Point a} {f : Unary} {m : Query}

theorem cold_cell (h : Cold (O i) z) : z.1.lit = false := by
  have q : z.1.wash = z.1 := congrArg Prod.fst (show wash z = z from h)
  exact (congrArg Shape.lit q.symm).trans z.1.washed.2.2

theorem cold_plain (s : Spine) : Cold (O 0) (plain s) := rfl
theorem cold_dot (i n : Nat) : Cold (O i) (dot n) := rfl
theorem cold_id (i : Nat) : Cold (D i) identity := fun _ _ q => q
theorem cold_reset (h : Cold (O i) z) : Cold (D i) (reset z) := fun _ _ _ => h

theorem cold_fresh (i n : Nat) : Cold (D i) (fresh n) := by
  intro x y q
  have e : wash x = y := q
  subst y
  rfl

theorem Cold.apply {g : Point (a ⇒ b)} (h : Cold (a ⇒ b) g) (u : Cold a x) :
    Cold b (ap g x) := h _ _ u

theorem cold_context (h : Cold (K i) m) : Cold (D i) (context m) := by
  intro x y g
  exact h (reset x) (reset y) (fun _ _ _ => g)

theorem cold_body (h : Cold (D i) f) (n : Nat) : (body n f).lit = false :=
  cold_cell (h.apply (cold_dot i n))

theorem cold_trace (h : Cold (K i) m) (n : Nat) : (trace n m).lit = false :=
  cold_cell (h.apply (cold_fresh i n))

theorem twin_view (a : Ty) :
    (∀ c x y, wash x = y → Twin a (up a c x) (up a false y)) ∧
    (∀ u v, Twin a u v → wash (down a u) = down a v) := by
  induction a with
  | atom => exact ⟨fun _ _ _ p => p,fun _ _ p => p⟩
  | arr a b ih iu =>
    constructor
    · rintro c x _ rfl
      intro u v p
      rw [ap_up,ap_up,← ih.2 _ _ p]
      exact iu.1 _ _ _ rfl
    · intro u v p
      rw [down_ap,down_ap]
      have h (n : Nat) : wash (down b (ap u (probe a n))) = down b (ap v (probe a n)) :=
        iu.2 _ _ (p _ _ (ih.1 false _ _ rfl))
      simp only [← h]
      rfl

theorem twin_rigid (a : Ty) (c : Bool) (s : Spine) :
    Twin a (up a c (plain s)) (up a false (plain s)) := (twin_view _).1 c _ _ rfl

theorem twin_value {e g : Env Γ} (p : ∀ {b} (j : Var Γ b), Twin b (e j) (g j)) (c : Bool)
    (t : Tm Γ a) : Twin a (value c e t) (value false g t) := by
  induction t with
  | var x => exact p x
  | con i => exact twin_rigid _ c (fun _ => .con i)
  | app _ _ ih iu => exact ih p _ _ (iu p)
  | lam _ ih =>
    intro x y q
    rw [value_lam,value_lam]
    apply ih
    intro _ i
    cases i with
    | vz => exact q
    | vs i => exact p i

theorem cold_value {e : Env Γ} (h : ∀ {b} (j : Var Γ b), Cold b (e j)) (t : Tm Γ a) :
    Cold a (value false e t) := twin_value h false t

theorem twins (t : Tm Γ a) (c : Bool) :
    Twin a (value c (names c) t) (value false (names false) t) :=
  twin_value (fun i => twin_rigid _ c (fun _ => .var i.level)) c t

end Matching.Callback
