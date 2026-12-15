import Semantics

/-! A strictly monotone price for beta reduction and for replacing
a parameter by a fixed closed term. This is NOT a model of conversion. -/
namespace Matching.OnceSix
variable {Γ Δ : Ctx} {a b : Ty} {i j : Nat}

abbrev Basis (_ : Nat) := Nat
abbrev Num := Val Basis
abbrev Rates := Assignment Basis

/-- Separation by at least n. The function case adds the argument gap. -/
def Gap : (a : Ty) → Nat → Num a → Num a → Prop
  | .atom _, n, x, y => Nat.le (Nat.add n y) x
  | a ⇒ b, n, f, g => ∀ m x y, Gap a m x y → Gap b (n+m) (f x) (g y)

theorem shrink {x y : Num a} (e : Gap a j x y) (h : i ≤ j) : Gap a i x y := by
  induction a generalizing i j with
  | atom => exact Nat.le_trans (Nat.add_le_add_right h _) e
  | arr _ _ _ ih =>
    rw [Gap] at e ⊢
    exact fun m u v p => ih (e m u v p) (Nat.add_le_add_right h m)

structure Gauge (a : Ty) where
  make : Nat → Num a
  read : Num a → Nat

def gauge : (a : Ty) → Gauge a
  | .atom _ => ⟨id,id⟩
  | a ⇒ b =>
    ⟨fun n x => (gauge b).make (n + (gauge a).read x),
      fun f => (gauge b).read (f ((gauge a).make 0))⟩

theorem measures (a : Ty) :
    (∀ n i j, n + j ≤ i → Gap a n ((gauge a).make i) ((gauge a).make j)) ∧
    (∀ n x y, Gap a n x y → n + (gauge a).read y ≤ (gauge a).read x) := by
  induction a with
  | atom => exact ⟨fun _ _ _ h => h,fun _ _ _ h => h⟩
  | arr a b l r =>
    constructor
    · intro n i j h
      rw [Gap]
      intro m x y e
      exact r.1 _ (i + (gauge a).read x) (j + (gauge a).read y)
        (by have u := l.2 m x y e; omega)
    · intro n f g h
      rw [Gap] at h
      exact r.2 n _ _ (h 0 _ _ (l.1 0 0 0 (Nat.le_refl 0)))

def raise : (a : Ty) → Nat → Num a → Num a
  | .atom _, n, x => Nat.add n x
  | _ ⇒ b, n, f => fun x => raise b n (f x)

theorem raising {x y : Num a} (e : Gap a j x y) (m n : Nat) (h : i + n ≤ m) :
    Gap a (i+j) (raise a m x) (raise a n y) := by
  induction a generalizing j with
  | atom =>
    have step (u v : Nat) (q : j + v ≤ u) : i + j + (n + v) ≤ m + u := by omega
    exact step x y e
  | arr _ _ _ ih =>
    rw [Gap] at e ⊢
    intro k u v z
    rw [Nat.add_assoc]
    exact ih (e k u v z)

theorem raise_zero (a : Ty) (x : Num a) : raise a 0 x = x := by
  induction a with
  | atom => exact Nat.zero_add _
  | arr _ _ _ ih => exact funext fun u => ih (x u)

theorem premium {x y : Num a} (e : Gap a 0 x y) (n : Nat) :
    Gap a n (raise a n x) y := by
  have h := raising (i := n) e n 0 (Nat.le_refl _)
  rwa [raise_zero] at h

def price {Γ : Ctx} {a : Ty} (e : Rates Γ) : Tm Γ a → Num a
  | .var x => e x
  | .con _ => (gauge _).make 0
  | .app f s => (price e f) (price e s)
  | @Tm.lam c _ b t => fun x => raise b ((gauge c).read x + 1) (price (extend x e) t)

theorem price_ren (t : Tm Γ a) (ρ : Ren Γ Δ) (e : Rates Δ) :
    price e (ren ρ t) = price (fun x => e (ρ x)) t := by
  induction t generalizing Δ with
  | var | con => rfl
  | app _ _ l r => simp only [ren,price,l,r]
  | lam _ ih =>
    simp only [ren,price,ih]
    funext v
    congr 2
    funext _ i
    cases i <;> rfl

theorem price_sub (t : Tm Γ a) (σ : Sub Γ Δ) (e : Rates Δ) :
    price e (sub σ t) = price (fun x => price e (σ x)) t := by
  induction t generalizing Δ with
  | var | con => rfl
  | app _ _ l r => simp only [sub,price,l,r]
  | lam _ ih =>
    simp only [sub,price,ih]
    funext v
    congr 2
    funext _ i
    cases i with
    | vz => rfl
    | vs i => simp only [slift,price_ren,extend,shift]

def Ordered (e f : Rates Γ) := ∀ {a} (x : Var Γ a), Gap a 0 (e x) (f x)

theorem above {x y : Num a} (z : Gap a i x y) {e f : Rates Γ} (h : Ordered e f) :
    Ordered (extend x e) (extend y f) := by
  intro _ k
  cases k with
  | vz => exact shrink z (Nat.zero_le _)
  | vs k => exact h k

theorem binder {s t : Tm (a :: Γ) b} {e f : Rates Γ}
    (p : ∀ m x y, Gap a m x y → Gap b i (price (extend x e) s) (price (extend y f) t)) :
    Gap (a ⇒ b) i (price e (.lam s)) (price f (.lam t)) := by
  rw [Gap]
  intro m x y k
  have h := (measures a).2 _ _ _ k
  rw [Nat.add_comm i m]
  exact raising (p m x y k) ((gauge a).read x + 1) ((gauge a).read y + 1) (by omega)

theorem priced (t : Tm Γ a) {e f : Rates Γ} (h : Ordered e f) :
    Gap a 0 (price e t) (price f t) := by
  induction t with
  | var i => exact h i
  | con _ => exact (measures _).1 0 0 0 (Nat.le_refl _)
  | app _ _ l r =>
    have u := l h
    rw [Gap] at u
    exact u 0 _ _ (r h)
  | lam _ ih => exact binder fun _ _ _ k => ih (above k h)

end Matching.OnceSix
