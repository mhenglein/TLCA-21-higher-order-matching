import TraceCutFirst

/-! A single positive bit guarantees exact replacement in the
code model. The two ground arguments of a selector can be the
results of any two proposed answers. -/
namespace Matching.TraceCut

open Cellular (Bits V zero off Env raw Real run add evalD)

variable {Γ Δ : Ctx} {i : Nat} {a : Ty} {D : Nat → Type}

def dark : Env Γ := fun {b} _ => ⟨zero b,Cellular.real_zero b⟩

def Trial.light (p : Trial Γ) : Env Γ := fun j => evalD (p.give j) dark

def Sends (s : Spine) : (a : Ty) → V a → Obj a → Prop
  | .atom _, b, v => b = true → v = s
  | .arr a b, f, g => ∀ x y, Sends s a x y → Sends s b (f x) (g y)

theorem sends_zero (s : Spine) (a : Ty) (x : Obj a) : Sends s a (zero a) x := by
  induction a with
  | atom => exact fun h => nomatch h
  | arr _ _ _ ih => exact fun _ _ _ => ih _

theorem send (s : Spine) (t : Tm Γ a) (e : Assignment Bits Γ) (v : Assignment Tree Γ)
    (h : ∀ {b} (j : Var Γ b), Sends s b (e j) (v j)) :
    Sends s a (eval off e t) (eval rigid v t) := by
  induction t with
  | var j => exact h j
  | con => exact sends_zero _ _ _
  | app _ _ l r =>
    have q := l e v h
    rw [Sends] at q
    exact q _ _ (r e v h)
  | lam _ ih =>
    intro x y z
    apply ih (extend x e) (extend y v)
    intro b j
    cases j with
    | vz => exact z
    | vs j => exact h j

abbrev Pair (Γ : Ctx) (i : Nat) := Ty.atom i :: .atom i :: Γ
abbrev Gate (Γ : Ctx) (i : Nat) := Tm (Pair Γ i) (.atom i)

def lamp (p : Trial Γ) (i : Nat) (b : Bool) : Env (Pair Γ i) :=
  add (a := .atom i) ⟨b,.bit i b⟩ (add (a := .atom i) ⟨!b,.bit i _⟩ p.light)

def Takes (g : Gate Γ i) (p : Trial Γ) (b : Bool) := run g (lamp p i b) = true

def picked {X : Type} (b : Bool) (x y : X) := if b then x else y

def paste (g : Gate Γ i) (x y : Tm Γ (.atom i)) : Tm Γ (.atom i) :=
  sub (push x (push y vars)) g

theorem choose {g : Gate Γ i} {p : Trial Γ} {b : Bool} (h : Takes g p b)
    (x y : Tm Γ (.atom i)) : p.see (paste g x y) = p.see (picked b x y) := by
  unfold Trial.see paste
  rw [eval_sub]
  refine send _ g (raw (lamp p i b)) _ ?_ h
  intro _ j
  cases j with
  | vz => cases b <;> intro e <;> first | rfl | cases e
  | vs j =>
    cases j with
    | vz => cases b <;> intro e <;> first | rfl | cases e
    | vs j =>
      apply send _ (p.give j) (raw dark) reflectVars
      exact fun _ => sends_zero _ _ _

end Matching.TraceCut
