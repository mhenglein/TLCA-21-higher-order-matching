import Examples
import Interpolation

namespace Matching.Counting

open Examples
abbrev D := A ⇒ A
abbrev R := D ⇒ A
abbrev H := R ⇒ A
abbrev Y := H ⇒ A
abbrev Binary := A ⇒ A ⇒ A

def stack : Nat → Ctx
  | 0 => [H]
  | j+1 => D :: stack j

def mainVar : (j : Nat) → Var (stack j) H
  | 0 => .vz
  | j+1 => .vs (mainVar j)

variable {Γ : Ctx} {a b : Ty} {j : Nat}

inductive From (t : Tm Γ A) : {b : Ty} → Tm Γ b → Prop
  | done : From t t
  | step {b c : Ty} {f : Tm Γ (b ⇒ c)} {u : Tm Γ b}
      (l : Long u) (h : From t (.app f u)) : From t f

theorem start {t : Tm Γ A} {f : Tm Γ b} (h : Head f) (p : From t f) :
    (∃ a i, From t (.con i : Tm Γ a)) ∨
    (∃ a, ∃ x : Var Γ a, From t (.var x)) := by
  induction f with
  | var x => exact Or.inr ⟨_,x,p⟩
  | con i => exact Or.inl ⟨_,i,p⟩
  | lam => cases h
  | app _ _ ih _ =>
    cases h with
    | app k l => exact ih k (.step l p)

theorem finish {s t : Tm Γ A} (p : From t s) : t = s := by
  cases p
  rfl

theorem once {t : Tm Γ A} {f : Tm Γ (a ⇒ A)} (h : From t f) :
    ∃ u, Long u ∧ t = .app f u := by
  cases h with
  | step l p => exact ⟨_,l,finish p⟩

theorem heads {t : Tm (stack j) A} (i : Var (stack j) a) (p : From t (.var i)) :
    From t (.var (mainVar j)) ∨ ∃ y : Var (stack j) D, From t (.var y) := by
  suffices (∀ {Γ : Ctx} (ρ : Ren (stack j) Γ) (s : Tm Γ A), From s (.var (ρ i)) →
      From s (.var (ρ (mainVar j))) ∨ ∃ y : Var Γ D, From s (.var y)) from
    this (fun x => x) t p
  clear t p
  induction j generalizing a with
  | zero =>
    cases i with
    | vz => exact fun _ _ p => Or.inl p
    | vs x => cases x
  | succ j ih =>
    cases i with
    | vz => exact fun ρ _ p => Or.inr ⟨ρ .vz,p⟩
    | vs x => exact fun ρ s p => ih x (fun y => ρ (.vs y)) s p

theorem split_long {t : Tm (stack j) A} (l : Long t) :
    (∃ a i, From t (.con i : Tm (stack j) a)) ∨
    (∃ u, Long u ∧ t = .app (.var (mainVar j)) u) ∨
    (∃ y : Var (stack j) D, ∃ u, Long u ∧ t = .app (.var y) u) := by
  cases l with
  | base h =>
    rcases start h .done with p | ⟨_,i,z⟩
    · exact Or.inl p
    rcases heads i z with q | ⟨y,q⟩
    · exact Or.inr (Or.inl (once q))
    · exact Or.inr (Or.inr ⟨y,once q⟩)

def root : Code → Code
  | .app _ f _ => root f
  | t => t

def read (e : Assignment Tree Γ) (t : Tm Γ A) := eval rigid e t 0

theorem neutral {t : Tm Γ A} {f : Tm Γ a} (p : From t f)
    (e : Assignment Tree Γ) (s : Spine) (v : eval rigid e f = (bridge a).up s) :
    root (read e t) = root (s 0) ∧
      (∀ i, read e t = .con i → a = A ∧ HEq f t ∧ s 0 = .con i) := by
  induction p generalizing s with
  | done =>
    have z : read e t = s 0 := congrFun v 0
    exact ⟨congrArg root z,fun _ h => ⟨rfl,HEq.rfl,z.symm.trans h⟩⟩
  | @step b c f u _ _ ih =>
    let p : Spine := fun n => .app b (s n) ((bridge b).down (eval rigid e u) n)
    have k : eval rigid e (.app f u) = (bridge c).up p := by
      rw [eval,v]; rfl
    obtain ⟨z,j⟩ := ih p k
    refine ⟨z,?_⟩
    intro i h
    obtain ⟨_,_,r⟩ := j i h
    cases r

theorem const_root {t : Tm Γ A} {i : Nat} (p : From t (.con i : Tm Γ a))
    (e : Assignment Tree Γ) : root (read e t) = .con i :=
  (neutral p e (fun _ => .con i) rfl).1

theorem const_only {t : Tm Γ A} {i m : Nat} (p : From t (.con i : Tm Γ a))
    {e : Assignment Tree Γ} (h : read e t = .con m) : t = .con m := by
  obtain ⟨rfl,q,z⟩ := (neutral p e (fun _ => .con i) rfl).2 m h
  cases z
  exact (eq_of_heq q).symm

end Matching.Counting
