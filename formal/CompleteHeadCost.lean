import Generate

/-! A strict interpretation of application. Every operand contributes at
least its value at zero arguments, even when the operator erases it. -/
namespace Matching.CompleteHead

abbrev Scalar (_ : Nat) := Nat
abbrev Rate := Val Scalar
abbrev Rates := Assignment Scalar

def zero : (a : Ty) → Rate a
  | .atom _ => (0 : Nat)
  | _ ⇒ b => fun _ => zero b

def toll (n : Nat) : (a : Ty) → Rate a → Rate a
  | .atom _, x => Nat.add x n
  | _ ⇒ b, f => fun u => toll n b (f u)

def mass : (a : Ty) → Rate a → Nat
  | .atom _, x => x
  | a ⇒ b, f => mass b (f (zero a))

def Cmp (k : Nat) : (a : Ty) → Rate a → Rate a → Prop
  | .atom _, x, y => Nat.le (Nat.add x k) y
  | a ⇒ b, f, g => ∀ u v, Cmp 0 a u v → Cmp k b (f u) (g v)

variable {Γ Δ : Ctx} {a b : Ty} {k l : Nat} {x y : Rate a} {f g : Rate (a ⇒ b)}

theorem cmp_zero (a : Ty) : Cmp 0 a (zero a) (zero a) := by
  induction a with
  | atom => exact Nat.le_refl _
  | arr _ _ _ ih => rw [Cmp]; exact fun _ _ _ => ih

theorem cmp_le (h : Cmp k a x y) (le : l ≤ k) : Cmp l a x y := by
  induction a with
  | atom => exact Nat.le_trans (Nat.add_le_add_left le _) h
  | arr _ _ _ ih =>
    rw [Cmp] at h ⊢
    exact fun _ _ e => ih (h _ _ e)

theorem cmp_mass (h : Cmp k a x y) : mass a x + k ≤ mass a y := by
  induction a with
  | atom => exact h
  | arr a _ _ ih =>
    rw [Cmp] at h
    exact ih (h _ _ (cmp_zero a))

theorem cmp_toll {n m : Nat} (h : Cmp k a x y) (le : n + l ≤ m) :
    Cmp (k+l) a (toll n a x) (toll m a y) := by
  induction a with
  | atom i =>
    change (show Nat from x) + k ≤ (show Nat from y) at h
    change (show Nat from x) + n + (k+l) ≤ (show Nat from y) + m
    omega
  | arr _ _ _ ih =>
    rw [Cmp] at h ⊢
    exact fun _ _ e => ih (h _ _ e)

theorem cmp_pay {n : Nat} (h : Cmp 0 a x y) (le : k ≤ n) :
    Cmp k a x (toll n a y) := by
  induction a with
  | atom =>
    exact Nat.add_le_add (show (show Nat from x) ≤ (show Nat from y) from h) le
  | arr _ _ _ ih =>
    rw [Cmp] at h ⊢
    exact fun _ _ e => ih (h _ _ e)

def ap (f : Rate (a ⇒ b)) (u : Rate a) := toll (mass a u + 1) b (f u)

theorem cmp_ap (hf : Cmp k (a ⇒ b) f g) (hu : Cmp l a x y) :
    Cmp (k+l) b (ap f x) (ap g y) := by
  rw [Cmp] at hf
  apply cmp_toll (hf _ _ (cmp_le hu (Nat.zero_le _)))
  have := cmp_mass hu
  omega

def charge : {Γ : Ctx} → {a : Ty} → Rates Γ → Tm Γ a → Rate a
  | _, _, e, .var x => e x
  | _, a, _, .con _ => zero a
  | _, _, e, .app f s => ap (charge e f) (charge e s)
  | _, _, e, .lam t => fun u => charge (extend u e) t

def Related (e d : Rates Γ) := ∀ {a} (x : Var Γ a), Cmp 0 a (e x) (d x)

theorem related_more {e d : Rates Γ} (h : Related e d) (u : Cmp 0 a x y) :
    Related (extend x e) (extend y d) := by
  intro b i
  cases i with
  | vz => exact u
  | vs x => exact h x

theorem cmp_charge {e d : Rates Γ} (h : Related e d) (t : Tm Γ a) :
    Cmp 0 a (charge e t) (charge d t) := by
  induction t with
  | var x => exact h x
  | con => exact cmp_zero _
  | app _ _ ih iu => exact cmp_ap (ih h) (iu h)
  | lam _ ih =>
    rw [Cmp]
    exact fun _ _ u => ih (related_more h u)

theorem charge_ren (t : Tm Γ a) (ρ : Ren Γ Δ) (e : Rates Δ) :
    charge e (ren ρ t) = charge (fun x => e (ρ x)) t := by
  induction t generalizing Δ with
  | var | con => rfl
  | app _ _ ih ih' => simp only [ren, charge, ih, ih']
  | lam _ ih =>
    simp only [ren, charge, ih]
    funext v
    congr 1
    funext _ i
    cases i <;> rfl

theorem charge_sub (t : Tm Γ a) (σ : Sub Γ Δ) (e : Rates Δ) :
    charge e (sub σ t) = charge (fun x => charge e (σ x)) t := by
  induction t generalizing Δ with
  | var | con => rfl
  | app _ _ ih ih' => simp only [sub, charge, ih, ih']
  | lam _ ih =>
    simp only [sub, charge, ih]
    funext v
    congr 1
    funext _ i
    cases i with
    | vz => rfl
    | vs i => simp only [slift, charge_ren, extend, shift]

theorem cmp_beta {e d : Rates Γ} (h : Related e d) (t : Tm (a :: Γ) b) (s : Tm Γ a) :
    Cmp 1 b (charge e (sub (single s) t)) (charge d (.app (.lam t) s)) := by
  rw [charge_sub]
  have eq : (fun c (x : Var (a :: Γ) c) => charge e (single s x)) =
      @extend _ a _ (charge e s) e := by
    funext _ x
    cases x <;> rfl
  rw [eq]
  exact cmp_pay (cmp_charge (related_more h (cmp_charge h s)) t) (Nat.le_add_left _ _)

end Matching.CompleteHead
