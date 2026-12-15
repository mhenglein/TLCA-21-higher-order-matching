import LoftEraseProtected
import Relabel

namespace Matching.Loft

open Profile (Mask)
open SelectorUse (Env Family)

variable {Γ Δ : Ctx} {a : Ty}

/-- Keep bound variables and replace every free variable and rigid symbol
by a function that returns the designated constant at its result atom. -/
def erase (d : Nat) (t : Tm Γ a) : Tm Γ a :=
  sub (fun {b} _ => blank d Γ b) (Relabel.map (fun b _ => blank d [] b) t)

theorem Protected.whenOn {v : Family Γ a} {t : Tm Γ a} (h : Head t) (n : Nat)
    (e : ∀ m, m n = true → Conv (v m) t) : Protected a v :=
  .neutral ⟨t,[n],h,Visit.positive t,fun m k => e m (k n List.mem_cons_self)⟩

theorem Protected.assign (I : Relabel.Image) (q : Mask → Bool) (n : Nat)
    (ok : ∀ m, m n = true → q m = true) (t : Tm Γ a) (e : Env Γ Δ)
    (h : ∀ {b} (j : Var Γ b), Protected b (fun m => e m j)) :
    Protected a (fun m => sub (e m) (if q m then t else Relabel.map I t)) := by
  induction t generalizing Δ with
  | var j =>
    simp only [Relabel.map,ite_self,sub]
    exact h j
  | con j =>
    apply Protected.whenOn (.con j) n
    intro m k
    rw [ite_eq_left (ok m k)]
    exact .refl _
  | app f x l r =>
    apply (Protected.app (l e h) (r e h)).change
    intro m
    split <;> exact .refl _
  | @lam a Γ b t ih =>
    let u : Family (a :: Δ) b :=
      fun m => sub (slift (e m)) (if q m then t else Relabel.map I t)
    apply Protected.change (v := fun m => .lam (u m))
    · apply Protected.lam
      intro Ξ ρ v g
      simp only [u,under_lam]
      apply ih
      intro c j
      cases j with
      | vz => exact g
      | vs j => exact (h j).rename ρ
    · intro m
      unfold u
      split <;> exact .refl _

theorem Protected.always (t : Tm Γ a) : Protected a (fun _ => t) := by
  have h : ∀ {b} (j : Var Γ b), Protected b (fun _ => .var j) :=
    fun j => .neutral ⟨.var j,[],.var _,Nat.zero_le _,fun _ _ => .refl _⟩
  have p := Protected.assign (fun _ i => .con i) (fun _ => true) 0
    (fun _ _ => rfl) t (fun _ => vars) h
  simp only [ite_true,sub_id] at p
  exact p

theorem erasures (t : Tm Γ a) (d n : Nat) :
    Protected a (fun m => if m n then t else erase d t) := by
  let e : Env Γ Γ := fun m {b} j => if m n then .var j else blank d Γ b
  have h : ∀ {b} (j : Var Γ b), Protected b (fun m => e m j) := by
    intro b j
    apply Protected.whenOn (.var j) n
    intro m k
    simp only [e,k,ite_true]
    exact .refl _
  apply (Protected.assign (fun b _ => blank d [] b) (fun m => m n) n
    (fun _ k => k) t e h).change
  intro m
  by_cases k : m n = true
  · have z : @e m = @vars Γ := by funext b j; simp only [e,k,ite_true,vars]
    rw [ite_eq_left k,ite_eq_left k,z,sub_id]
    exact .refl _
  · have z : @e m = fun b _ => blank d Γ b := by funext b j; simp only [e,ite_eq_right k]
    rw [ite_eq_right k,ite_eq_right k,z]
    exact .refl _

end Matching.Loft
