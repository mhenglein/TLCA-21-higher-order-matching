import Neutral

/-! Find occurrences that force a finite choice of normal answer.
    Check raw terms so that an argument of function type can still
    have a visible head before eta expansion. -/
namespace Matching.Exposure

variable {Γ Δ : Ctx} {a b c : Ty} {m : Nat} {σ : Sub Γ Δ}

def solid (m : Nat) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Bool
  | _, _, .var j => decide (m ≤ j.level)
  | _, _, .con _ => true
  | _, _, .lam _ => false
  | _, _, .app f _ => solid m f

def inert (m : Nat) (x : Tm Γ a) := decide (a = .atom a.result) || solid m x

def seen (m : Nat) : {Γ : Ctx} → {a : Ty} → Tm Γ a → List Nat
  | _, _, .var j => if j.level < m then [j.level] else []
  | _, _, .con _ => []
  | _, _, .lam v => seen m v
  | _, _, .app f x =>
    if solid m f then seen m f ++ seen m x
    else if inert m x then seen m f else []

def Rigid (m : Nat) (σ : Sub Γ Δ) :=
  ∀ {a} (i : Var Γ a), m ≤ i.level → Head (σ i)

theorem below (h : Rigid m σ) (a : Ty) : Rigid m (slift (b := a) σ) := by
  intro b j l
  cases j with
  | vz => exact .var _
  | vs i => exact (rename _ shift).2.2.2 (h i l)

theorem neutral {t : Tm Γ a} (r : Rigid m σ) (s : solid m t = true) :
    Neutral (sub σ t) := by
  induction t with
  | var i => exact ⟨_,.refl _,r i (of_decide_eq_true s)⟩
  | con => exact ⟨_,.refl _,.con _⟩
  | lam => cases s
  | app f x ih _ =>
    obtain ⟨v,p,h⟩ := ih r s
    exact ⟨_,.app p (correct _).1,.app h (correct _).2⟩

theorem usable {t : Tm Γ a} (r : Rigid m σ) (s : inert m t = true) :
    Neutral (sub σ t) := by
  rcases Bool.or_eq_true _ _ |>.mp s with h | h
  · cases a with
    | atom => exact ground _
    | arr => cases (of_decide_eq_true h)
  · exact neutral r h

theorem type_eq {i : Var Γ a} {j : Var Γ b} (h : i.level = j.level) : a = b := by
  induction i generalizing b with
  | vz =>
    cases j with
    | vz => rfl
    | vs j => exact False.elim ((Nat.ne_of_lt j.lt) h.symm)
  | vs i ih =>
    cases j with
    | vz => exact False.elim ((Nat.ne_of_lt i.lt) h)
    | vs => exact ih h

/-- Size after the leading lambda block. At a rigid spine we can
    use the smaller depth of the neutral prefix before eta expansion. -/
def body (t : Tm Γ a) := depth (normal t) - a.arity

def Fits (u : Tm Δ b) (d : Nat) (K : Sig) :=
  body u ≤ d ∧ symbols (normal u) ⊆ K

def Reaches (u : Tm Δ b) (t : Tm Δ a) (q : Bool) :=
  (q = true → ∃ v, Conv t v ∧ Head v ∧ Fits u (depth v) (symbols v)) ∧
  Fits u (body t) (symbols (normal t))

theorem finish {u : Tm Δ b} {t v : Tm Δ a} (e : Conv t v) (h : Head v)
    (p : Fits u (depth v) (symbols v)) : Reaches u t true := by
  refine ⟨fun _ => ⟨v,e,h,p⟩,?_⟩
  obtain ⟨d,k⟩ := exposed h
  obtain ⟨y,z⟩ := p
  change body u ≤ depth (normal t) - a.arity ∧ _
  rw [same e]
  exact ⟨by omega,fun _ m => k (z m)⟩

theorem argument {i : Var Γ b} {f : Tm Γ (a ⇒ c)} {x : Tm Γ a}
    (r : Rigid m σ) (h : solid m f = true)
    (w : i.level ∈ seen m f ∨ i.level ∈ seen m x)
    (l : i.level ∈ seen m f → Reaches (σ i) (sub σ f) (solid m f))
    (k : i.level ∈ seen m x → Reaches (σ i) (sub σ x) (solid m x)) :
    Reaches (σ i) (sub σ (.app f x)) true := by
  rcases w with p | p
  · obtain ⟨g,e,j,d,s⟩ := (l p).1 h
    apply finish (Conv.app e (correct (sub σ x)).1) (.app j (correct _).2)
    exact ⟨Nat.le_trans d (Nat.le_max_left _ _),fun _ y => List.mem_append_left _ (s y)⟩
  · obtain ⟨g,e,j⟩ := neutral r h
    obtain ⟨d,s⟩ := (k p).2
    apply finish (Conv.app e (correct (sub σ x)).1) (.app j (correct _).2)
    simp only [body] at d
    simp only [Fits,depth,body]
    exact ⟨by omega,fun _ y => List.mem_append_right _ (s y)⟩

theorem scan (t : Tm Γ a) (i : Var Γ b) (r : Rigid m σ) (w : i.level ∈ seen m t) :
    Reaches (σ i) (sub σ t) (solid m t) := by
  induction t generalizing Δ with
  | var j =>
    rw [seen] at w
    split at w
    · next l =>
      have e := List.mem_singleton.mp w
      cases type_eq e
      cases Var.inj e
      rw [solid]
      exact ⟨by simp [Nat.not_le.mpr l],Nat.le_refl _,fun _ y => y⟩
    · cases w
  | con => cases w
  | @lam a Γ c v ih =>
    obtain ⟨d,k⟩ := (ih (.vs i) (below r a) w).2
    have z := rename (normal (σ i)) (shift : Ren Δ (a :: Δ))
    simp only [slift,body,normal_ren,z.1,z.2.1] at d k
    refine ⟨by simp [solid],?_⟩
    simp only [Fits,sub,body,normal_lam,depth,symbols,Ty.arity]
    exact ⟨by omega,k⟩
  | @app Γ a c f x l k =>
    rw [seen] at w
    rw [solid]
    by_cases h : solid m f = true
    · rw [ite_eq_left h] at w
      rw [h]
      exact argument r h (List.mem_append.mp w) (l i r) (k i r)
    rw [ite_eq_right h] at w
    split at w
    · next g =>
      obtain ⟨d,s⟩ := (l i r w).2
      obtain ⟨p,q⟩ := apply_neutral (sub σ f) (usable r g)
      simp only [body,Ty.arity] at d
      rw [sub]
      refine ⟨fun y => False.elim (h y),?_,fun _ y => q (s y)⟩
      unfold body
      omega
    · cases w

end Matching.Exposure
