import Neutral

/-! With a ground input, a closed function either erases its argument
    or leaves its entire long form in the answer. Two distinct ground
    constants distinguish the alternatives. -/
namespace Matching.GroundSite
open Exposure

abbrev Base (i : Nat) := Ty.atom i

variable {Γ Δ : Ctx} {a b : Ty} {i : Nat} {z : Tm [] (Base i)}

def node (i : Nat) (ρ : Sub Γ []) (t : Tm Γ a) : List (Tm [] (Base i)) :=
  if e : a = Base i then [e ▸ sub ρ t] else []

def sites (i : Nat) : {Γ : Ctx} → {a : Ty} → Sub Γ [] → Tm Γ a → List (Tm [] (Base i))
  | _, _, ρ, .var x => node i ρ (.var x)
  | _, a, ρ, .con j => node i ρ (.con j : Tm _ a)
  | _, _, ρ, .app f s => node i ρ (.app f s) ++ (sites i ρ f ++ sites i ρ s)
  | _, _, ρ, .lam t => sites i (push (spare [] _) ρ) t

theorem transported (t : Tm Γ a) (η : Ren Γ Δ) (ρ : Sub Δ []) :
    node i ρ (ren η t) = node i (fun j => ρ (η j)) t := by
  simp only [node,sub_ren]

theorem preserves (t : Tm Γ a) (η : Ren Γ Δ) (ρ : Sub Δ []) :
    sites i ρ (ren η t) = sites i (fun j => ρ (η j)) t := by
  induction t generalizing Δ with
  | var => rfl
  | con => rfl
  | app f x l r =>
    simp only [ren,sites,l,r]
    rw [← transported (Tm.app f x) η ρ]
    rfl
  | lam t h =>
    rw [ren,sites,sites,h]
    congr 1
    funext _ j
    cases j <;> rfl

def Inside (z : Tm [] (Base i)) (u : Tm Δ a) :=
  ∀ ρ : Sub Δ [], z ∈ sites i ρ u

theorem contains (w : Tm [] (Base i)) : Inside w w := by
  intro ρ
  have n : w ∈ node i ρ w := by
    rw [empty_unique ρ vars]
    simp [node,sub_id]
  cases w with
  | var x => cases x
  | con => exact n
  | app => exact List.mem_append_left _ n

def Tracks (z : Tm [] (Base i)) (x y p q : Tm Δ a) :=
  x = y ∨ (p ≠ q ∧ Inside z x)

theorem shifted {x y p q : Tm Δ a} (h : Tracks z x y p q) (b : Ty) :
    Tracks z (ren (shift (a := b)) x) (ren shift y) (ren shift p) (ren shift q) := by
  rcases h with rfl|⟨e,k⟩
  · exact .inl rfl
  refine .inr ⟨fun same => e ?_,?_⟩
  · have l (t : Tm Δ a) : sub (single (spare Δ b)) (ren shift t) = t := by
      rw [sub_ren]
      exact sub_id t
    exact (l p).symm.trans ((congrArg (sub (single (spare Δ b))) same).trans (l q))
  · intro ρ
    rw [preserves]
    exact k _

theorem through (t : Tm Γ a) {σ τ ρ φ : Sub Γ Δ}
    (h : ∀ {c} (j : Var Γ c), Tracks z (σ j) (τ j) (ρ j) (φ j)) :
    Tracks z (sub σ t) (sub τ t) (sub ρ t) (sub φ t) := by
  induction t generalizing Δ with
  | var j => exact h j
  | con => exact .inl rfl
  | @lam _ b _ u ih =>
    have g := ih (σ := slift σ) (τ := slift τ) (ρ := slift ρ) (φ := slift φ) (by
      intro _ j
      cases j with
      | vz => exact .inl rfl
      | vs j => exact shifted (h j) _)
    rcases g with w|⟨e,k⟩
    · exact .inl (congrArg Tm.lam w)
    · exact .inr ⟨fun r => e (Tm.lam.inj r),fun _ => k _⟩
  | app f x l r =>
    rcases l h with w|⟨e,k⟩
    · rcases r h with v|⟨e,k⟩
      · exact .inl (by simp only [sub,w,v])
      · refine .inr ⟨?_,fun ρ =>
          List.mem_append_right _ (List.mem_append_right _ (k ρ))⟩
        intro eq
        simp only [sub,Tm.app.injEq,heq_eq_eq,true_and] at eq
        exact e eq.2
    · refine .inr ⟨?_,fun ρ =>
        List.mem_append_right _ (List.mem_append_left _ (k ρ))⟩
      intro eq
      simp only [sub,Tm.app.injEq,heq_eq_eq,true_and] at eq
      exact e eq.1

theorem tested (f : Tm [] (Base i ⇒ b)) (u v : Tm [] (Base i)) :
    Conv (.app f u) (.app f v) ∨
    (¬Conv (.app f (.con 0)) (.app f (.con 1)) ∧
       Inside (normal u) (normal (.app f u))) := by
  obtain ⟨g,c,l,_⟩ := normal_exists f
  cases l with
  | @lam _ _ _ t h =>
    have beta (w : Tm [] (Base i)) :
        normal (.app f w) = sub (single (normal w)) t := by
      have p : Heads (single (normal w)) := by
        intro _ j
        cases j with
        | vz => cases (correct w).2 with | base e => exact e
        | vs j => cases j
      exact (same ((Conv.app c (correct w).1).trans (.beta _ _))).trans
        (fixed ((stable _ p).1 h))
    have r := through (z := normal u) t (σ := single (normal u)) (τ := single (normal v))
      (ρ := single (Tm.con 0)) (φ := single (Tm.con 1)) (by
        intro _ j
        cases j with
        | vz => exact .inr ⟨(by intro p; cases p),contains _⟩
        | vs j => cases j)
    rcases r with w|⟨e,k⟩
    · left
      have eq := (beta u).trans (w.trans (beta v).symm)
      exact (correct _).1.trans (eq.symm ▸ (correct (.app f v)).1.symm)
    · refine .inr ⟨fun d => e ?_,by rw [beta]; exact k⟩
      have eq := same d
      rw [beta,beta,fixed (.base (.con _)),fixed (.base (.con _))] at eq
      exact eq

def options (i : Nat) (t : Tm [] b) := sites i vars (normal t)

theorem split (f : Tm [] (Base i ⇒ b)) (u : Tm [] (Base i)) (t : Tm [] b) :
    Conv (.app f u) t ↔
      (Conv (.app f (.con 0)) t ∧ Conv (.app f (.con 1)) t) ∨
      ∃ v ∈ options i t, Conv (.app f v) t ∧ Conv u v := by
  constructor
  · intro h
    have hit (r : Nat) := tested f u (.con r)
    have mem (inside : Inside (normal u) (normal (.app f u))) :
        ∃ v ∈ options i t, Conv (.app f v) t ∧ Conv u v := by
      refine ⟨normal u,?_,((Conv.app (.refl _) (correct u).1).symm.trans h),(correct u).1⟩
      rw [options,← same h]
      exact inside _
    rcases hit 0 with p|q
    · rcases hit 1 with w|s
      · exact .inl ⟨p.symm.trans h,w.symm.trans h⟩
      · exact .inr (mem s.2)
    · exact .inr (mem q.2)
  · rintro (⟨p,q⟩|⟨v,_,r,s⟩)
    · rcases tested f u (.con 0) with w|e
      · exact w.trans p
      · exact False.elim (e.1 (p.trans q.symm))
    · exact (Conv.app (.refl _) s).trans r

end Matching.GroundSite
