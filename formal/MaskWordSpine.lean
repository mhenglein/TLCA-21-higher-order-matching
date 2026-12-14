import MaskWordOpen

/-! A closed property of neutral spines. Function arguments need their
actual derivations. At a ground argument we also have the property itself. -/
namespace Matching.MaskWord

open Rows

variable {k : Nat}

def Finish {m : Nat} (R : (Fin m → B) → Prop) :
    (A : Ty) → (Fin m → M.Value A) → Prop
  | .atom _, x => R x
  | .arr _ _, _ => True

def Spine (w : World M.Base k) (R : (Fin w.n → B) → Prop) :
    (A : Ty) → (Fin w.n → M.Value A) → Prop
  | .atom _, x => R x
  | .arr c d, f => ∀ x, Gives w c x → Finish R c x →
    Spine w R d (fun i => f i (x i))

variable {w : World M.Base k} {R : (Fin w.n → B) → Prop}

theorem close {A : Ty} {x : Fin w.n → M.Value A} {b : Bool}
    (p : Der K M.interp k w A x b)
    (vars : ∀ {c} {y}, w.given c y → Spine w R c y)
    (u : R (fun _ => a)) (v : R (fun _ => blank)) (f : ∀ y : Fin w.n → B, R (fun i => F (y i))) :
    if b then Finish R A x else Spine w R A x := by
  induction p with
  | var g => exact vars g
  | @con w A j g =>
    change (A,j) ∈ [(D,2),(O,1),(D,2),(O,1)] ∨ (∃ i, A = Ty.atom i ∧ j = 0) at g
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at g
    rcases g with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | ⟨i,rfl,rfl⟩
    · exact fun y _ _ => f y
    · exact u
    · exact fun y _ _ => f y
    · exact u
    · exact v
  | app _ h l r => exact l vars u v f _ h (r vars u v f)
  | base _ ih => exact ih vars u v f
  | lam _ _ => exact True.intro

theorem spine_word {n : Nat} {v : Fin w.n → Word n}
    (p : ∀ (x : Fin w.n → Vec n) (y : Fin w.n → B),
      (∀ j, Gives w D (fun i => x i j)) → Gives w O y →
      R (fun i => feed (v i) (x i) (y i))) :
    Spine w R (T n) v := by
  induction n with
  | zero => exact fun y h _ => p (fun _ => Fin.elim0) y (fun j => Fin.elim0 j) h
  | succ n ih =>
    intro z hz _
    apply ih
    intro x y hx hy
    apply p (fun i => push (z i) (x i)) y _ hy
    intro j
    cases j using Fin.cases with
    | zero => exact hz
    | succ j => exact hx j

end Matching.MaskWord
