import Fourth

/-! Charge an ordinary binder only for a descent from one of its occurrences
    into an argument whose leading lambdas bind at least one function.
    A bound on the number of such descents is per binder, per branch. -/
namespace Matching.Reuse

open Ground Visibility

abbrev Labels (Γ : Ctx) := ∀ {a}, Var Γ a → Nat

variable {a b : Ty} {Γ : Ctx} {K : Nat}

def addLabel (e : Labels Γ) (n : Nat) : Labels (a :: Γ)
  | _, .vz => n
  | _, .vs i => e i

def zeroes : Labels Γ := fun _ => 0

def label : {Γ : Ctx} → {a : Ty} → Tm Γ a → Labels Γ → Nat
  | _, _, .var x, e => e x
  | _, _, .app f _, e => label f e
  | _, _, _, _ => 0

def tick (a : Ty) (n : Nat) := if a.order ≤ 2 then 0 else n

def tally : {Γ : Ctx} → {a : Ty} → Tm Γ a → Labels Γ → Nat
  | _, _, .var _, _ | _, _, .con _, _ => 0
  | _, _, .lam t, e => tally t (addLabel e 0)
  | _, _, .app (a := a) f t, e =>
    max (tally f e) (tick a (label f e) + tally t e)

def trips (t : Tm (a :: Γ) b) := tally t (addLabel zeroes 1)

/-- No restriction on rigid binders. The flag classifies the leading block. -/
def Limited (K : Nat) : {Γ : Ctx} → {a : Ty} → Roles Γ → Bool → Tm Γ a → Prop
  | _, _, _, _, .var _ | _, _, _, _, .con _ => True
  | _, _, r, q, .lam t => (q = false → trips t ≤ K) ∧ Limited K (more r q) q t
  | _, _, r, _, .app f t => Limited K r false f ∧ Limited K r (fixed r f) t

theorem subadd (t : Tm Γ a) (e f g : Labels Γ) (n : Nat)
    (h : ∀ {b} (i : Var Γ b), e i ≤ f i + n * g i) :
    label t e ≤ label t f + n * label t g ∧
    tally t e ≤ tally t f + n * tally t g := by
  induction t with
  | var i => exact ⟨h i,Nat.zero_le _⟩
  | con i => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | lam t ih =>
    refine ⟨Nat.zero_le _,(ih (addLabel e 0) (addLabel f 0) (addLabel g 0) ?_).2⟩
    intro a i
    cases i with
    | vz => exact Nat.zero_le _
    | vs j => exact h j
  | @app Γ a b u t ihu iht =>
    obtain ⟨hu,du⟩ := ihu e f g h
    have dt := (iht e f g h).2
    have ht : tick a (label u e) ≤ tick a (label u f) + n * tick a (label u g) := by
      unfold tick
      split
      · exact Nat.zero_le _
      · exact hu
    refine ⟨hu,?_⟩
    simp only [tally]
    refine Nat.max_le.mpr ⟨Nat.le_trans du (Nat.add_le_add (Nat.le_max_left _ _)
      (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))),?_⟩
    refine Nat.le_trans (Nat.add_le_add ht dt) ?_
    refine Nat.le_trans ?_ (Nat.add_le_add (Nat.le_max_right _ _)
      (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)))
    rw [Nat.mul_add]
    omega

/-- On a goal, the first coordinate pays for the whole leading block.
    On a head, the second pays for any one of its argument blocks. -/
def rates (K : Nat) : Ty → Nat × Nat
  | .atom _ => (0,0)
  | a ⇒ b =>
    ((rates K b).1 + charge a + K * (rates K a).2,
     max (rates K a).1 (rates K b).2)

def labels (K : Nat) (r : Roles Γ) : Labels Γ :=
  fun {a} i => if r i then 0 else (rates K a).2

theorem baseRate (a : Ty) (h : a.order ≤ 1) : rates K a = (0,0) := by
  cases a with
  | atom => rfl
  | arr a b =>
    have q : a.order + 1 ≤ 1 := (Nat.max_le.mp h).1
    have p := a.pos
    omega

theorem lowRate (a : Ty) (h : a.order ≤ 2) : (rates K a).1 = 0 := by
  induction a with
  | atom => rfl
  | arr a b _ ih =>
    have l : a.order + 1 ≤ 2 ∧ b.order ≤ 2 := Nat.max_le.mp h
    have p : a.order ≤ 1 := Nat.le_of_succ_le_succ l.1
    simp only [rates,baseRate a p,free_first a p,ih l.2,Nat.mul_zero,Nat.add_zero]

theorem ordinary (t : Tm Γ a) (h : Head t) (r : Roles Γ) (q : fixed r t = false) :
    (rates K a).2 ≤ label t (labels K r) := by
  induction t with
  | var i => simp [label,labels,show r i = false from q]
  | con i => cases q
  | lam => cases h
  | app f t ih _ =>
    cases h with
    | app hf _ =>
      have z := ih hf r q
      rw [rates] at z
      exact Nat.le_trans (Nat.le_max_right _ _) z

theorem enter (u : Tm Γ (a ⇒ b)) (h : Head u) (r : Roles Γ) (q : fixed r u = false) :
    (rates K a).1 ≤ tick a (label u (labels K r)) := by
  unfold tick
  split
  · next p => exact Nat.le_of_eq (lowRate a p)
  · have z := ordinary (K := K) u h r q
    rw [rates] at z
    exact Nat.le_trans (Nat.le_max_left _ _) z

theorem introBound (t : Tm (a :: Γ) b) (r : Roles Γ) (q : Bool)
    (s : q = false → trips t ≤ K) :
    tally t (labels K (more r q)) + charge a + (rates K b).1 ≤
      tally (.lam t) (labels K r) + (rates K (a ⇒ b)).1 := by
  let n := if q then 0 else (rates K a).2
  have h : ∀ {c} (i : Var (a :: Γ) c),
      labels K (more r q) i ≤ addLabel (labels K r) 0 i + n * addLabel zeroes 1 i := by
    intro c i
    cases i with
    | vz => simp [labels,more,addLabel,n]
    | vs i => exact Nat.le_add_right _ _
  have z := (subadd t _ _ _ n h).2
  have p : n * trips t ≤ K * (rates K a).2 := by
    cases q with
    | true => simp [n]
    | false =>
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (s rfl)
  unfold trips at p
  simp only [tally,rates]
  omega

end Matching.Reuse
