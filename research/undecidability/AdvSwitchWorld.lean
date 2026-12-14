import AdvSwitchCost

/-! In addition to the costs, keep the ordinary logical relations
at each individual environment. This allows comparison of two methods
of passing a unary argument to an arbitrary higher-order term. -/
namespace Matching.Adversary.Switch

open Trim
open Powers (Counts Model Tape offset offset_zero offset_add black dark up nil)

variable {J : Type} {a b : Ty} {Γ : Ctx}

structure Order where
  R : Option Nat → Option Nat → Prop
  refl : ∀ x, R x x
  move : ∀ n x y, R x y → R (offset n x) (offset n y)

def related (r : Order) : (a : Ty) → Model a → Model a → Prop
  | .atom _, x, y => r.R x y
  | .arr a b, f, g => ∀ x y, related r a x y → related r b (f x) (g y)

theorem black_rel (r : Order) (a : Ty) : related r a (black a) (black a) := by
  induction a with
  | atom => exact r.refl none
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem related_term (r : Order) (t : Tm Γ a) (e f : Assignment Counts Γ)
    (p : ∀ {c} (j : Var Γ c), related r c (e j) (f j)) :
    related r a (eval dark e t) (eval dark f t) := by
  induction t with
  | var i => exact p i
  | con => exact black_rel _ _
  | app _ _ ih k => exact ih e f p _ _ (k e f p)
  | lam _ ih =>
    intro u v h
    apply ih (extend u e) (extend v f)
    intro _ x
    cases x with
    | vz => exact h
    | vs i => exact p i

abbrev Col (J : Type) (a : Ty) := Run J → Tape → Model a

def Local (v : Col J a) :=
  ∀ s e r, related r a (v s e) (v s e)

def Ground (v : Run J → Tape → Option Nat) :=
  (∀ s e, v s e = none) ∨
    ∃ j w, Cost w ∧ ∀ s e, v s e = offset (w s) (e j)

def Good : (a : Ty) → Col J a → Prop
  | .atom _, v => Ground v
  | .arr a b, f => ∀ (ρ : Nat → Nat) (u : Col J a), Local u → Good a u →
      Good b (fun s e => f s (e ∘ ρ) (u s e))

structure Safe (v : Col J a) : Prop where
  localRel : Local v
  good : Good a v

theorem Safe.rename {v : Col J a} (h : Safe v) (ρ : Nat → Nat) :
    Safe (fun s e => v s (e ∘ ρ)) := by
  refine ⟨fun s _ => h.localRel s _,?_⟩
  cases a with
  | atom =>
    rcases h.good with k | ⟨j,w,c,k⟩
    · exact Or.inl (fun s e => k s _)
    · exact Or.inr ⟨ρ j,w,c,fun s e => k s _⟩
  | arr => exact fun τ => h.good (τ ∘ ρ)

theorem Safe.ap {f : Col J (a ⇒ b)} {x : Col J a} (p : Safe f) (q : Safe x) :
    Safe (a := b) (fun s e => f s e (x s e)) :=
  ⟨fun s e r => p.localRel s e r _ _ (q.localRel s e r),p.good id x q.localRel q.good⟩

theorem bottom (a : Ty) : Good (J := J) a (fun _ _ => black a) := by
  induction a with
  | atom => exact Or.inl fun _ _ => rfl
  | arr _ _ _ ih => exact fun _ _ _ _ => ih

theorem safe_term (t : Tm Γ a) (v : Run J → Tape → Assignment Counts Γ)
    (p : ∀ {b} (j : Var Γ b), Safe (fun s e => v s e j)) :
    Safe (fun s e => eval dark (v s e) t) := by
  induction t with
  | var j => exact p j
  | con => exact ⟨fun _ _ _ => black_rel _ _,bottom _⟩
  | app _ _ ih k => exact (ih v p).ap (k v p)
  | lam t ih =>
    refine ⟨fun s e r => related_term r (.lam t) _ _ (fun j => (p j).localRel s e r),?_⟩
    intro ρ u a b
    apply Safe.good
    apply ih (fun s e => extend (u s e) (v s (e ∘ ρ)))
    intro _ i
    cases i with
    | vz => exact ⟨a,b⟩
    | vs j => exact (p j).rename ρ

theorem coordinate (j : Nat) : Safe (J := J) (a := o) (fun _ e => e j) :=
  ⟨fun _ _ r => r.refl _,Or.inr ⟨j,fun _ => 0,fixed _,fun _ _ => (offset_zero _).symm⟩⟩

theorem Ground.move {v : Run J → Tape → Option Nat} (h : Ground v)
    {w : Run J → Nat} (c : Cost w) : Ground (fun s e => offset (w s) (v s e)) := by
  rcases h with k | ⟨j,p,d,k⟩
  · exact Or.inl (fun s e => by dsimp only; rw [k]; rfl)
  · exact Or.inr ⟨j,_,c.add d,fun s e => by dsimp only; rw [k,offset_add]⟩

theorem shifts {w : Run J → Nat} (c : Cost w) :
    Safe (a := U) (fun s _ => offset (w s)) :=
  ⟨fun _ _ r => r.move _,fun _ _ _ h => Ground.move h c⟩

theorem next_safe : Safe (J := J) (a := U) (fun _ _ => up) := by
  have h : up = offset 1 := by
    funext y
    cases y <;> simp [up,offset,Nat.add_comm]
  rw [h]
  exact shifts (fixed 1)

def Silent (f : Col J U) := ∃ v, Ground v ∧ ∀ s e y, f s e y = v s e

def Moves (f : Col J U) := ∃ w, Cost w ∧ ∀ s e, f s e = offset (w s)

theorem unary {f : Col J U} (p : Safe f) : Silent f ∨ Moves f := by
  have h : Ground (fun s e => f s (e ∘ Nat.succ) (e 0)) :=
    ((p.rename Nat.succ).ap (coordinate 0)).good
  rcases h with k | ⟨j,w,c,k⟩
  · exact Or.inl ⟨fun _ _ => none,Or.inl (fun _ _ => rfl),fun s e y => k s (Powers.front y e)⟩
  · cases j with
    | zero => exact Or.inr ⟨w,c,fun s e => funext fun y => k s (Powers.front y e)⟩
    | succ j =>
      exact Or.inl ⟨_,Or.inr ⟨j,w,c,fun _ _ => rfl⟩,fun s e y => k s (Powers.front y e)⟩

end Matching.Adversary.Switch
