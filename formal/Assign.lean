import Outputs
import Simplify

/-! If every observable result of an atom is given by the same closed
    term, any unknown ending in that atom can ignore all its arguments. -/
namespace Matching.Focus
variable {i : Nat} {Γ Δ : Ctx} {a b : Ty}

def fixed : (Γ : Ctx) → (a : Ty) → Tm [] (.atom a.result) → Tm Γ a
  | _, .atom _, x => sub empty x
  | Γ, .arr a b, x => .lam (fixed (a :: Γ) b x)

def atDepth (x : Tm [] (.atom i)) : Spine := eval rigid reflectVars x

def usable (t : Tm [] b) (x : Tm [] (.atom i)) :=
  clearBelow i (atDepth x 0) && matchesAt i (atDepth x) (mark i b) 0 (nf t)

theorem highest (a : Ty) (x : Tm [] (.atom a.result)) (d : Nat) (v : Obj a)
    (e : Assignment Tree Γ) :
    Rel ⟨a.result,d,atDepth x d⟩ a v (eval rigid e (fixed Γ a x)) := by
  induction a generalizing Γ with
  | atom i =>
    erw [fixed,eval_sub]
    have eq : (fun {c} (j : Var [] c) => eval rigid e (empty j)) = @reflectVars [] := by
      funext _ j
      cases j
    rw [eq]
    exact bit.mpr (fun _ => rfl)
  | arr a b _ ih =>
    rw [Rel]
    intro u t _
    exact ih x (v u) (extend t e)

theorem fix_first (v : Tm (a :: Γ) b) (t : Tm [] b) (x : Tm [] (.atom a.result))
    (h : usable t x = true) (σ : Sub (a :: Γ) []) (m : Conv (sub σ v) t) :
    Conv (sub (push (fixed [] a x) (fun j => σ (.vs j))) v) t := by
  let τ : Sub (a :: Γ) [] := push (fixed [] a x) (fun j => σ (.vs j))
  obtain ⟨u,c⟩ := (Bool.and_eq_true _ _).mp h
  rw [← m.same_nf] at c
  refine conv_iff.mpr (Eq.trans ?_ m.same_nf)
  apply Eq.symm
  apply read_family u _ c
  intro d z
  let w : Watch := ⟨a.result,d,atDepth x d⟩
  have p : Aligned w (fun j => eval rigid reflectVars (σ j))
      (fun j => eval rigid reflectVars (τ j)) := by
    intro r j
    cases j with
    | vz => exact highest a x d _ reflectVars
    | vs j => exact term (w := w) z (σ (.vs j)) _ _ (by intro _ y; cases y)
  have f : Rel w b (eval rigid reflectVars (sub σ v)) (eval rigid reflectVars (sub τ v)) := by
    rw [eval_sub,eval_sub]
    exact term z _ _ _ p
  exact (view (w := w) z b).1 _ _ f 0

end Matching.Focus
