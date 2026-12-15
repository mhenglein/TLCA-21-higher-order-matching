import SixBeta

/-! Price the parameters strictly above their closed alternatives.
A simultaneous switch then earns at least one unit for every changed site. -/
namespace Matching.OnceSix
open OnceFive
variable {Γ Δ : Ctx} {a b : Ty} {m d : Nat} {K : List Nat}

/-- The original parameters have levels below m. -/
def tax (m : Nat) (x : Var Γ a) := if x.level < m then 1 else 0

def bill (m : Nat) (K : List Nat) : {Γ : Ctx} → {a : Ty} → Nat → Tm Γ a → Nat
  | _, _, d, .var x => if d ∈ K then 0 else tax m x
  | _, _, _, .con _ => 0
  | _, _, d, .app f s => bill m K d f + bill m K (d+1) s
  | _, _, d, .lam t => bill m K d t

theorem identity_lift (Γ : Ctx) (a : Ty) : @slift Γ Γ a vars = @vars (a :: Γ) := by
  funext _ i
  cases i <;> rfl

theorem mix_used (K : List Nat) (d : Nat) (t : Tm Γ a) (u : Uses [] t) (τ : Sub Γ Γ)
    (h : ∀ {b} (i : Var Γ b), Uses [] (τ i)) : Uses [] (mix K d t vars τ) := by
  induction t generalizing d with
  | var i =>
    rw [mix]
    split
    · trivial
    · exact h i
  | con _ => exact u
  | app _ _ l r => exact ⟨l d u.1 τ h,r (d+1) u.2 τ h⟩
  | lam _ ih =>
    rw [mix,identity_lift,Uses]
    apply ih d u
    intro _ i
    cases i with
    | vz => trivial
    | vs i => exact used _ (h i) _

def Tariff (m : Nat) (τ : Sub Γ Γ) (e f : Rates Γ) :=
  m ≤ Γ.length ∧ Ordered e f ∧
    ∀ {a} (x : Var Γ a), Gap a (tax m x) (e x) (price f (τ x))

theorem uplift {τ : Sub Γ Γ} {e f : Rates Γ} {x y : Num a} {n : Nat}
    (w : Tariff m τ e f) (k : Gap a n x y) :
    Tariff m (slift τ) (extend x e) (extend y f) := by
  refine ⟨Nat.le_succ_of_le w.1,above k w.2.1,?_⟩
  intro b i
  cases i with
  | vz =>
    rw [tax,Var.level,ite_eq_right (Nat.not_lt_of_le w.1)]
    exact shrink k (Nat.zero_le _)
  | vs i =>
    simp only [tax,Var.level,extend,slift,price_ren,shift]
    exact w.2.2 i

theorem switch_gap (t : Tm Γ a) (d : Nat) {τ : Sub Γ Γ} {e f : Rates Γ}
    (w : Tariff m τ e f) : Gap a (bill m K d t) (price e t) (price f (mix K d t vars τ)) := by
  induction t generalizing d with
  | var x =>
    simp only [bill,mix]
    split
    · exact w.2.1 x
    · exact w.2.2 x
  | con _ => exact (measures _).1 0 0 0 (Nat.le_refl _)
  | app _ _ l r =>
    have p := l d w
    rw [Gap] at p
    exact p _ _ _ (r (d+1) w)
  | lam _ ih =>
    rw [mix,identity_lift]
    exact binder fun _ _ _ k => ih d (uplift w k)

def zero : Rates Γ := fun {a} _ => (gauge a).make 0

def rates (A : Sub Γ Δ) : Rates Γ :=
  fun {a} x => raise a 1 (price (zero (Γ := Γ)) (sub blank (A x)))

theorem closed_price (t : Tm Δ a) (e f : Rates Γ) :
    price e (sub blank t) = price f (sub blank t) := by
  rw [price_sub,price_sub]
  congr 1
  funext b i
  have h (c : Ty) {Ξ : Ctx} (l r : Rates Ξ) : price l (spare Ξ c) = price r (spare Ξ c) := by
    induction c generalizing Ξ with
    | atom => rfl
    | arr _ _ _ ih =>
      simp only [spare,price]
      funext s
      exact congrArg _ (ih _ _)
  exact h b e f

theorem initial (A : Sub Γ Δ) :
    Tariff Γ.length (fun i => sub blank (A i)) (rates A) (rates A) := by
  have base : Ordered (zero (Γ := Γ)) zero := fun _ => (measures _).1 0 0 0 (Nat.le_refl _)
  refine ⟨Nat.le_refl _,?_,?_⟩
  · intro a i
    exact raising (i := 0) (priced (sub blank (A i)) base) 1 1 (Nat.le_refl _)
  · intro a i
    dsimp only [rates]
    rw [tax,ite_eq_left i.lt,closed_price (A i) (rates A) zero]
    exact premium (priced _ base) 1

end Matching.OnceSix
