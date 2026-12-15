import ChoiceRows

/-! From a long test, descend through lambdas and rigid heads.
Stop on every branch at the first call to the tested value. -/
namespace Matching.Choice

open Visibility (heads)

variable {A a b : Ty} {Γ : Ctx}

def calls (e : Frame A Γ) : {b : Ty} → Tm Γ b → Bool
  | _, .var j => ask (e j)
  | _, .app f _ => calls e f
  | _, _ => false

def parts : {Γ : Ctx} → {b : Ty} → Frame A Γ → Tm Γ b → Nat → List (Row A)
  | _, _, e, .lam t, n => parts (extendBy e n) t (n+1)
  | _, _, e, t@(.var _), n => if calls e t then [⟨e,t,n⟩] else []
  | _, _, e, t@(.app f u), n =>
      if calls e t then [⟨e,t,n⟩] else parts e f n ++ parts e u n
  | _, _, _, .con _, _ => []

def Direct (e : Frame A Γ) (t : Tm Γ a) (n : Nat) :=
  calls e t = true ∧ A.result = a.result ∧
  (∀ s : Spine, eval rigid (data e (constant s A)) t = constant s a) ∧
  parts e t n = [⟨e,t,n⟩]

def Fixed (e : Frame A Γ) (t : Tm Γ a) (n : Nat) :=
  calls e t = false ∧ Ready (parts e t n) ∧
    ∃ c : Obj A → Spine,
      (∀ x, eval rigid (data e x) t = (bridge a).up (c x)) ∧
      (∀ x, cost x (parts e t n) + 1 ≤ heads (c x n)) ∧
      (∀ x y, Same x y (parts e t n) ↔ c x n = c y n)

def Solved (e : Frame A Γ) (t : Tm Γ a) (n : Nat) :=
  Ready (parts e t n) ∧
  (∀ x, cost x (parts e t n) ≤ heads (observe e t n x)) ∧
  (∀ x y, Same x y (parts e t n) ↔ observe e t n x = observe e t n y)

variable {e : Frame A Γ} {n : Nat} {f : Tm Γ (a ⇒ b)} {u : Tm Γ a}

theorem direct_app (h : Direct e f n) : Direct e (.app f u) n := by
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro s
    rw [eval,h.2.2.1]; rfl
  · rw [parts,calls,ite_eq_left h.1]

theorem fixed_app (h : Fixed e f n) (p : Solved e u n) : Fixed e (.app f u) n := by
  obtain ⟨d,r,c,g,l,v⟩ := h
  have eq : parts e (.app f u) n = parts e f n ++ parts e u n := by
    rw [parts,calls,d]; rfl
  refine ⟨d,eq.symm ▸ ready_append r p.1,?_⟩
  refine ⟨fun x m => .app a (c x m) (observe e u m x),?_,?_,?_⟩
  · intro x
    rw [eval,g]; rfl
  · intro x
    rw [eq,cost_append,heads]
    rw [Nat.add_right_comm]
    exact Nat.add_le_add (l x) (p.2.1 x)
  · intro x y
    rw [eq,same_append,v,p.2.2]
    simp

end Matching.Choice
