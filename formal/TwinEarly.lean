import TwinWindow

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

open Live (refs)

variable {Γ : Ctx} {a : Ty} {b : Note} {e f : Assignment Marks Γ}

def Thin (t : Tm Γ a) := ∀ k ∈ refs t, k < 3

theorem restricted (t : Tm Γ a) (e f g : Assignment Marks Γ)
    (p : ∀ {i} (j : Var Γ (.atom i)), Track b (e j) (f j) (g j))
    (q : ∀ {u v} (j : Var Γ (u ⇒ v)), j.level ∈ refs t → Three b (u ⇒ v) (e j) (f j) (g j)) :
    Three b a (eval muted e t) (eval muted f t) (eval muted g t) := by
  induction t with
  | @var Γ a j =>
    cases a with
    | atom => exact p j
    | arr => exact q j List.mem_cons_self
  | con j => exact muted_three _
  | app _ _ l r =>
    rw [refs] at q
    exact (l e f g p (fun j m => q j (List.mem_append_left _ m))) _ _ _
      (r e f g p (fun j m => q j (List.mem_append_right _ m)))
  | lam t ih =>
    intro x y z h
    apply ih (extend x e) (extend y f) (extend z g)
    · intro _ j
      cases j with
      | vz => exact h
      | vs j => exact p j
    · intro _ _ j w
      cases j with
      | vz => exact h
      | vs j => exact q j (List.mem_filter.mpr ⟨w,decide_eq_true j.lt⟩)

theorem Thin.stable {t : Tm Γ a} (h : Thin t) (k : Window e f) :
    Stable a (eval muted e t) (eval muted f t) :=
  fun b => restricted t e f f (fun i l => False.elim (k.left i l))
    (fun j v => k.early j (h _ v) b)

end Matching.Twin.GroundProbe
