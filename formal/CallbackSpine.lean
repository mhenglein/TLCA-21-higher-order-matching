import CallbackSyntax

/-! Saturated spines with a fixed argument type. -/
namespace Matching.Callback

def Iter (a b : Ty) : Nat → Ty
  | 0 => b
  | n+1 => a ⇒ Iter a b n

abbrev H (i m : Nat) := Iter (K i) (O i) m
abbrev G (i m : Nat) := Iter (O i) (O i) m

abbrev Vec (m : Nat) (α : Type) := Fin m → α

def feed {Γ : Ctx} {a b : Ty} : {m : Nat} → Tm Γ (Iter a b m) → Vec m (Tm Γ a) → Tm Γ b
  | 0, f, _ => f
  | _+1, f, x => feed (.app f (x 0)) (fun i => x i.succ)

def applyAll {a b : Ty} : {m : Nat} → Point (Iter a b m) → Vec m (Point a) → Point b
  | 0, f, _ => f
  | _+1, f, x => applyAll (ap f (x 0)) (fun i => x i.succ)

def host {i m : Nat} (y : Point (H i m)) : Host m :=
  fun r => applyAll (a := K i) (b := O i) y r

def gate {i m : Nat} (y : Point (G i m)) : Vector m → Cell :=
  fun x => applyAll (a := O i) (b := O i) y x

variable {i m n d : Nat} {Γ Δ : Ctx} {a b : Ty} {E : List Nat}
  {f : Point (Iter a b m)} {x : Vec m (Point a)}

theorem feed_app (c : Bool) (e : Env Γ) (f : Tm Γ (Iter a b m)) (x : Vec m (Tm Γ a)) :
    value c e (feed f x) = applyAll (a := a) (b := b) (value c e f) (fun j => value c e (x j)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [feed,applyAll,ih]; rfl

theorem feed_ren (ρ : Ren Γ Δ) (f : Tm Γ (Iter a b m)) (x : Vec m (Tm Γ a)) :
    ren ρ (feed f x) = feed (ren ρ f) (fun j => ren ρ (x j)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [feed,feed,ih]; rfl

theorem Real.all (h : Real (Iter a b m) d f) (p : ∀ j, Real a d (x j)) :
    Real b d (applyAll (a := a) (b := b) f x) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih (Real.apply h (p 0)) (fun j => p j.succ)

theorem Strong.all {f : Family (Iter a b m)} {x : Mode → Vec m (Point a)}
    (h : Strong E (Iter a b m) d f) (p : ∀ j, Strong E a d (fun k => x k j)) :
    Strong E b d (fun k => applyAll (a := a) (b := b) (f k) (x k)) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    exact ih (x := fun k j => x k j.succ) (Strong.apply h (p 0)) (fun j => p j.succ)

theorem Twin.all {g : Point (Iter a b m)} {y : Vec m (Point a)}
    (h : Twin (Iter a b m) f g) (p : ∀ j, Twin a (x j) (y j)) :
    Twin b (applyAll (a := a) (b := b) f x) (applyAll (a := a) (b := b) g y) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    exact ih (x := fun j => x j.succ) (y := fun j => y j.succ)
      (h _ _ (p 0)) (fun j => p j.succ)

end Matching.Callback
