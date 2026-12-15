import StirlingBoundLower

/-!
Definition 2.3 uses beta equality. This file proves the witnesses by
actual forward beta reductions, independently of the beta-eta conversion
test. The lower bound already excludes the larger class using Conv.
-/
namespace Matching.StirlingBound
noncomputable section

/-- Only reduction in closed applications is needed. No eta, symmetry,
    reduction under lambda, or expansion occurs in a witness derivation. -/
inductive Reduces : {a : Ty} → Tm [] a → Tm [] a → Prop where
  | refl {a : Ty} (t : Tm [] a) : Reduces t t
  | beta {a b : Ty} (t : Tm [a] b) (u : Tm [] a) :
      Reduces (.app (.lam t) u) (sub (single u) t)
  | app {a b : Ty} {f g : Tm [] (a ⇒ b)} {u v : Tm [] a} :
      Reduces f g → Reduces u v → Reduces (.app f u) (.app g v)
  | trans {a : Ty} {t u v : Tm [] a} : Reduces t u → Reduces u v → Reduces t v

variable {a b : Ty} {Γ : Ctx} {I : Type} {A : Ty}

theorem Reduces.conv {t u : Tm [] a} (e : Reduces t u) : Conv t u := by
  induction e with
  | refl => exact .refl _
  | beta => exact .beta _ _
  | app _ _ h k => exact .app h k
  | trans _ _ h k => exact .trans h k

theorem reduces_sub (t : Tm (a :: Γ) b) (σ : Sub Γ []) (u : Tm [] a) :
    Reduces (.app (.lam (sub (slift σ) t)) u) (sub (push u σ) t) := by
  have h := under_lam t σ (fun i => i) u
  have ident : @rlift [] [] a (fun i => i) = (fun _ i => i) := by
    funext _ x; cases x <;> rfl
  rw [ident,ren_id] at h
  simp only [ren_id] at h
  rw [← h]
  exact .beta _ _

/-- At an atom, a known result must be reached by reduction. Unsupported
    function symbols can always return unknown. -/
abbrev Result (i : Nat) := Option (Tm [] (.atom i))

def Reaches : (a : Ty) → Tm [] a → Val Result a → Prop
  | .atom _, t, z => ∀ u, z = some u → Reduces t u
  | .arr a b, f, q => ∀ u x, Reaches a u x → Reaches b (.app f u) (q x)

theorem before {t u : Tm [] a} {z : Val Result a}
    (h : Reduces t u) (k : Reaches a u z) : Reaches a t z := by
  induction a with
  | atom => exact fun v e => .trans h (k v e)
  | arr a b _ ih =>
    rw [Reaches] at k ⊢
    exact fun v x hv => ih (.app h (.refl v)) (k v x hv)

def unknown : (a : Ty) → Val Result a
  | .atom _ => none
  | .arr _ b => fun _ => unknown b

theorem unknown_ok (t : Tm [] a) : Reaches a t (unknown a) := by
  induction a with
  | atom => intro _ e; cases e
  | arr a b _ ih =>
    rw [Reaches]
    exact fun _ _ _ => ih _

def unary (i : Nat) : Val Result (o ⇒ o) :=
  fun v => Option.map (fun t => Tm.app (.con i) t) v

def resultModel : Constants Result
  | .atom _, i => some (.con i)
  | .arr a b, i =>
    if h : (a ⇒ b) = (o ⇒ o) then h.symm ▸ unary i else unknown (a ⇒ b)

theorem symbol_ok (a : Ty) (i : Nat) : Reaches a (.con i) (resultModel a i) := by
  cases a with
  | atom j =>
    intro u e
    cases Option.some.inj e
    exact .refl _
  | arr a b =>
    by_cases h : (a ⇒ b) = (o ⇒ o)
    · cases h
      rw [Reaches]
      intro u x hx v e
      change Option.map (fun t => Tm.app (.con i) t) x = some v at e
      obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp e
      exact .app (.refl _) (hx _ ht)
    · rw [resultModel,dite_eq_right h]
      exact unknown_ok _

theorem reduction_sound (t : Tm Γ a) (σ : Sub Γ []) (e : Assignment Result Γ)
    (h : ∀ {b} (x : Var Γ b), Reaches b (σ x) (e x)) :
    Reaches a (sub σ t) (eval resultModel e t) := by
  induction t with
  | var i => exact h i
  | con i => exact symbol_ok _ i
  | app t u ht hu =>
    have f := ht σ e h
    rw [Reaches] at f
    exact f _ _ (hu σ e h)
  | lam t ih =>
    rw [Reaches]
    intro u x hx
    apply before (reduces_sub t σ u)
    apply ih _ (extend x e)
    intro _ i
    cases i with
    | vz => exact hx
    | vs i => exact h i

theorem closed_reaches (t : Tm [] a) : Reaches a t (eval resultModel vacant t) := by
  have h := reduction_sound t vars vacant (by intro _ i; cases i)
  rw [sub_id] at h
  exact h

theorem output_result (w b : Bool) : eval resultModel vacant (goal w b) = some (goal w b) := by
  cases w <;> cases b <;> rfl

theorem witness_beta (p : Experiment I A) (H : I → Bool) (f : (I → Bool) → Bool) :
    Reduces (.app (witness p H) (test p f)) (goal p.wrap (f H)) := by
  have z := closed_reaches (.app (witness p H) (test p f))
  rw [witness_eval,output_result] at z
  exact z _ rfl

theorem beta_pair (p : Experiment I A) (H : I → Bool) :
    Reduces (.app (witness p H) (test p star)) (goal p.wrap false) ∧
    Reduces (.app (witness p H) (test p (changed H))) (goal p.wrap true) := by
  refine ⟨witness_beta p H star,?_⟩
  simpa only [changed,decide_true] using witness_beta p H (changed H)

end
end Matching.StirlingBound
