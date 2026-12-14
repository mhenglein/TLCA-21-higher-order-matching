import CallbackInk

/-! Inlining a gate introduces one unary binder. Its ground
children do not reference that binder. -/
namespace Matching.Callback

open TraceCut (Fits)
open Ground (higher expense)
open Live (narrow)

inductive Entry (Γ : Ctx) : {a : Ty} → Tm Γ a → Prop
  | direct (x : Var Γ a) : Entry Γ (.var x)
  | select (y : Var Γ (H i m)) (s : Word m) (u : Tm Γ (G i m))
      (p : ∀ e : Env Γ, renders e y s (value false e u)) : Entry Γ u

def PartialFit (n : Nat) : {a : Ty} → Tm Γ a → Prop
  | .atom _, t => ∃ u, Conv t u ∧ Fits n u
  | a ⇒ _, f => ∀ t : Tm Γ a, Fits n t → PartialFit n (.app f t)

variable {Γ Δ : Ctx} {a b : Ty} {n i m : Nat} {v t : Tm Γ a}

theorem Entry.renamed (w : Entry Γ t) (ρ : Ren Γ Δ) : Entry Δ (ren ρ t) := by
  cases w with
  | direct => exact .direct _
  | select y s u p =>
    refine .select (ρ y) s _ ?_
    intro e
    rw [value_ren]
    exact p (fun j => e (ρ j))

theorem PartialFit.congr (q : PartialFit n t) (h : Conv v t) : PartialFit n v := by
  induction a with
  | atom =>
    obtain ⟨x,k,p⟩ := q
    exact ⟨x,h.trans k,p⟩
  | arr a b _ ih =>
    exact fun u w => ih (q _ w) (.app h (.refl u))

theorem fit_app {f : Tm Γ (a ⇒ b)} (h : (higher Γ).length ≤ n)
    (p : narrow n f = true) (q : narrow n t = true) :
    narrow n (.app f t) = true :=
  (Bool.and_eq_true _ _).mpr ⟨Cellular.within _ h,(Bool.and_eq_true _ _).mpr ⟨p,q⟩⟩

theorem PartialFit.head (h : (higher Γ).length ≤ n) (p : Head t) (q : narrow n t = true) :
    PartialFit n t := by
  induction a with
  | atom => exact ⟨_,.refl _,.base p,q⟩
  | arr a b _ ih => exact fun _ w => ih (.app p w.1) (fit_app h q w.2)

theorem fits_offer (h : (higher Γ).length + 1 ≤ n) (s : Word m) (p : Fin m)
    (x : Tm Γ (O i)) (w : Fits n x) : Fits n (offer s p x) := by
  have e : (higher (D i :: Γ)).length ≤ n := by rw [Ground.higher_cons]; exact h
  have u := (Cellular.keeps x (shift : Ren Γ (D i :: Γ))).1 w.1
  have z := Live.ren_narrow x (shift : Ren Γ (D i :: Γ)) w.2
  have l := Cellular.within (a := K i) (n := n) (Γ := Γ)
  unfold offer
  split
  · exact ⟨.lam (.base (.app (.var _) u)),(Bool.and_eq_true _ _).mpr
      ⟨l _ (by omega),fit_app e (Cellular.within _ e) z⟩⟩
  · exact ⟨.lam u,(Bool.and_eq_true _ _).mpr ⟨l _ (by omega),z⟩⟩

theorem PartialFit.feed {f : Tm Γ (Iter a b m)} (p : PartialFit n f)
    (v : Vec m (Tm Γ a)) (q : ∀ j, Fits n (v j)) :
    PartialFit n (Callback.feed f v) := by
  induction m with
  | zero => exact p
  | succ m ih =>
    exact ih (f := .app f (v 0)) (p _ (q 0)) (fun j => v j.succ) (fun j => q _)

theorem PartialFit.gate {u : Tm Γ (G i m)}
    (p : ∀ v : Vec m (Tm Γ (O i)), (∀ j, Fits n (v j)) → PartialFit n (Callback.feed u v)) :
    PartialFit n u := by
  induction m with
  | zero => exact p Fin.elim0 (fun j => Fin.elim0 j)
  | succ m ih =>
    intro t h
    apply ih
    intro w v
    apply p (Fin.cases t w)
    intro j
    cases j using Fin.cases with
    | zero => exact h
    | succ j => exact v j

end Matching.Callback
