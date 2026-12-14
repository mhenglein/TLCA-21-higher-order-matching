import RepeatHeadTwinNames

/-! A simple substitution sends each variable to another variable
or to identity. At equality of head counts the original term did
not use any of the variables receiving identity. -/
namespace Matching.RepeatHead

open Profile (Simple Idle simple_under)
open Saturation (Form)
open Visit (size both_sizes)

def Remains (ρ : Sub Γ Δ) (t : Tm Γ a) :=
  ∀ e f : Inputs Γ, (∀ {b} (x : Var Γ b) y, ρ x = .var y → e x = f x) → Same t e f

def Reduced (K : Sig) (ρ : Sub Γ Δ) (t : Tm Γ a) (q : Bool) :=
  ∃ u, Conv (sub ρ t) u ∧ Form u q ∧ Uses K u ∧ size u ≤ size t ∧
    (size t ≤ size u → Remains ρ t)

variable {Γ Δ : Ctx} {a b : Ty} {K : Sig} {ρ : Sub Γ Δ}

theorem Remains.lam {t : Tm (a :: Γ) b} (h : Remains (slift ρ) t) :
    Remains ρ (.lam t) := by
  intro e f g v
  apply h
  intro _ x j p
  cases x with
  | vz => rfl
  | vs x =>
    change ren shift (ρ x) = .var j at p
    cases q : ρ x with
    | var y => exact g _ _ q
    | _ => rw [q] at p; cases p

theorem Reduced.app {f : Tm Γ (a ⇒ b)} {t : Tm Γ a} (h : Reduced K ρ f false)
    (w : Reduced K ρ t true) : Reduced K ρ (.app f t) false := by
  obtain ⟨u,p,l,g,m,y⟩ := h
  obtain ⟨v,q,k,r,n,z⟩ := w
  refine ⟨_,Conv.app p q,Head.app l k,⟨g,r⟩,Nat.add_le_add m n,?_⟩
  rw [both_sizes,both_sizes]
  exact fun _ e f a => ⟨y (by omega) e f a,z (by omega) e f a⟩

theorem reduce (t : Tm Γ a) (g : Uses K t) (σ : Sub Γ Δ) (w : Simple σ) :
    (Long t → Reduced K σ t true) ∧
    (Head t → Reduced K σ t false ∨ Idle (sub σ t)) := by
  induction t generalizing Δ with
  | var x =>
    rcases w x with ⟨y,e⟩ | p
    · have k : ∀ q, Form (.var x) q → Reduced K σ (.var x) q := by
        intro q l
        refine ⟨.var y,by rw [sub,e]; exact .refl _,?_,trivial,Nat.le_refl _,
          fun _ _ _ a => a x _ e⟩
        cases q
        · exact Head.var _
        · change Long _ at l
          cases l; exact Long.base (.var _)
      exact ⟨k true,fun l => .inl (k false l)⟩
    · refine ⟨?_,fun _ => .inr p⟩
      intro l
      cases l
      generalize σ x = z at p
      cases p
  | con j =>
    refine ⟨?_,fun _ => .inl ⟨.con j,.refl _,Head.con _,g,Nat.le_refl _,
      fun _ _ _ _ => trivial⟩⟩
    intro l; cases l
    exact ⟨.con j,.refl _,Long.base (.con _),g,Nat.le_refl _,fun _ _ _ _ => trivial⟩
  | lam t ih =>
    refine ⟨?_,by intro l; cases l⟩
    intro l
    cases l with
    | lam p =>
      obtain ⟨v,h,j,k,d,r⟩ := (ih g _ (simple_under w _)).1 p
      exact ⟨_,.lam h,Long.lam j,k,d,fun h => (r h).lam⟩
  | app f t l r =>
    have z (a : Head (.app f t)) : Reduced K σ (.app f t) false := by
      cases a with
      | app hf ht =>
        have y := (r g.2 σ w).1 ht
        rcases (l g.1 σ w).2 hf with p | p
        · exact p.app y
        · unfold Reduced
          rw [sub]
          generalize sub σ f = u at p ⊢
          cases p
          obtain ⟨v,h,k,i,m,_⟩ := y
          have d := Visit.positive f
          refine ⟨v,(Conv.beta (.var .vz) _).trans h,?_,i,by rw [both_sizes]; omega,?_⟩
          · exact Visit.ends k
          · intro b; rw [both_sizes] at b; omega
    refine ⟨?_,fun p => .inl (z p)⟩
    intro p
    cases p with
    | base h =>
      obtain ⟨v,w,a,b,c,d⟩ := z h
      exact ⟨v,w,Long.base a,b,c,d⟩

end Matching.RepeatHead
