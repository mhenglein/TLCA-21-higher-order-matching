import HeadLabels
import Decode

/-! A neutral term is headed by a variable or a rigid constant, with
    any number of long arguments. The head need not be saturated.
    Substituting these terms into a long form cannot create a redex. -/
namespace Matching.Exposure

variable {Γ Δ : Ctx} {a b : Ty}

def normal (t : Tm Γ a) : Tm Γ a := (Focus.decode (nf t) Γ a).getD t

theorem correct (t : Tm Γ a) : Conv t (normal t) ∧ Long (normal t) := by
  obtain ⟨u,e,l,q⟩ := normal_exists t
  rw [normal,← q,Focus.decoded]
  exact ⟨e,l⟩

theorem same {t u : Tm Γ a} (c : Conv t u) : normal t = normal u := by
  obtain ⟨v,_,_,p⟩ := normal_exists t
  rw [normal,normal,← c.same_nf,← p,Focus.decoded]
  rfl

theorem fixed {t : Tm Γ a} (l : Long t) : normal t = t := by
  rw [normal,(Tally.long_code _).1 l,Focus.decoded]
  rfl

theorem rename (t : Tm Γ a) (ρ : Ren Γ Δ) :
    depth (ren ρ t) = depth t ∧ symbols (ren ρ t) = symbols t ∧
    (Long t → Long (ren ρ t)) ∧ (Head t → Head (ren ρ t)) := by
  obtain ⟨r,d,l,h⟩ := Ground.ren_shape t ρ (AtomPath.alphabet _ _ (fun _ m => m))
  refine ⟨d,?_,l,h⟩
  clear r d l h
  induction t generalizing Δ with
  | var | con => rfl
  | app f x u v => simp only [ren,symbols,u,v]
  | lam t u => exact u _

theorem normal_ren (t : Tm Γ a) (ρ : Ren Γ Δ) :
    normal (ren ρ t) = ren ρ (normal t) :=
  (same ((correct t).1.rename ρ)).trans (fixed ((rename _ ρ).2.2.1 (correct t).2))

theorem normal_lam (v : Tm (a :: Γ) b) : normal (.lam v) = .lam (normal v) :=
  (same (.lam (correct v).1)).trans (fixed (.lam (correct v).2))

theorem room {t : Tm Γ a} (l : Long t) : a.arity < depth t := by
  induction a generalizing Γ with
  | atom => exact depth_pos _
  | arr _ _ _ ih =>
    cases l with
    | lam p => exact Nat.succ_lt_succ (ih p)

def Neutral (t : Tm Γ a) := ∃ f, Conv t f ∧ Head f

theorem ground (t : Tm Γ (.atom i)) : Neutral t := by
  refine ⟨_,(correct t).1,?_⟩
  have l := (correct t).2
  cases l with
  | base h => exact h

theorem exposed {v : Tm Γ a} (l : Head v) :
    depth v + a.arity ≤ depth (normal v) ∧ symbols v ⊆ symbols (normal v) := by
  induction a generalizing Γ with
  | atom =>
    rw [fixed (.base l)]
    exact ⟨Nat.le_refl _,fun _ m => m⟩
  | arr a b _ ih =>
    let x := Tm.var (.vz : Var (a :: Γ) a)
    have q : Conv v (.lam (.app (ren shift v) (normal x))) :=
      (Conv.eta v).trans (.lam (.app (.refl _) (correct x).1))
    obtain ⟨d,k,_,h⟩ := rename v (shift : Ren Γ (a :: Γ))
    obtain ⟨y,z⟩ := ih (.app (h l) (correct x).2)
    rw [same q,normal_lam,depth,symbols,Ty.arity]
    rw [depth,d] at y
    rw [symbols,k] at z
    exact ⟨by omega,fun _ m => z (List.mem_append_left _ m)⟩

def Heads (σ : Sub Γ Δ) := ∀ {c} (j : Var Γ c), Head (σ j)

theorem under {σ : Sub Γ Δ} (h : Heads σ) (b : Ty) : Heads (slift (b := b) σ) := by
  intro c j
  cases j with
  | vz => exact .var _
  | vs j => exact (rename _ shift).2.2.2 (h j)

theorem stable (v : Tm Γ a) {σ : Sub Γ Δ} (h : Heads σ) :
    (Long v → Long (sub σ v)) ∧ (Head v → Head (sub σ v)) := by
  induction v generalizing Δ with
  | var j => exact ⟨by intro l; cases l; exact .base (h j),fun _ => h j⟩
  | con j => exact ⟨by intro l; cases l; exact .base (.con _),fun _ => .con _⟩
  | lam v ih =>
    refine ⟨?_,by intro k; cases k⟩
    intro l
    cases l with
    | lam e => exact .lam ((ih (under h _)).1 e)
  | app f x u w =>
    have z : Head (.app f x) → Head (sub σ (.app f x)) := by
      intro p
      cases p with
      | app i j => exact .app ((u h).2 i) ((w h).1 j)
    exact ⟨by intro l; cases l with | base p => exact .base (z p),z⟩

theorem grows (v : Tm Γ a) (σ : Sub Γ Δ) :
    depth v ≤ depth (sub σ v) ∧ symbols v ⊆ symbols (sub σ v) := by
  induction v generalizing Δ with
  | var => exact ⟨depth_pos _,by simp [symbols]⟩
  | con => exact ⟨Nat.le_refl _,fun _ m => m⟩
  | lam v ih =>
    obtain ⟨p,q⟩ := ih (slift σ)
    exact ⟨Nat.succ_le_succ p,q⟩
  | app f x u w =>
    obtain ⟨p,q⟩ := u σ
    obtain ⟨r,s⟩ := w σ
    simp only [sub,depth,symbols]
    refine ⟨by omega,?_⟩
    intro _ m
    exact List.mem_append.mpr ((List.mem_append.mp m).imp (fun h => q h) (fun h => s h))

/-- Supplying a neutral argument costs at most the outer lambda. -/
theorem apply_neutral (f : Tm Γ (a ⇒ b)) {x : Tm Γ a} (e : Neutral x) :
    depth (normal f) ≤ depth (normal (.app f x)) + 1 ∧
    symbols (normal f) ⊆ symbols (normal (.app f x)) := by
  obtain ⟨g,c,l,_⟩ := normal_exists f
  obtain ⟨v,p,h⟩ := e
  cases l with
  | @lam _ _ _ t q =>
    have s : Heads (single v) := by
      intro _ j
      cases j with
      | vz => exact h
      | vs => exact .var _
    rw [same c,fixed (.lam q),same ((Conv.app c p).trans (.beta _ _)),
        fixed ((stable t s).1 q)]
    obtain ⟨d,k⟩ := grows t (single v)
    exact ⟨Nat.succ_le_succ d,k⟩

end Matching.Exposure
