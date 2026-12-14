import TwinProbe

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

/-- The first child can occur arbitrarily inside the argument
of a probe, and the surrounding program may use the signal
and second child without restriction. -/
inductive Access : (a : Ty) → Letter a → Letter a → Prop
  | host : Access Duo (signal true) (signal false)
  | sibling : Access R (last pushR) (last pushR)
  | probe (is : List Nat) (t : Tm Columns (groundArgs is D)) :
      Access (groundArgs is A) (GroundProbe.probe true is t) (GroundProbe.probe false is t)

theorem access {a : Ty} {u v : Letter a} (p : Access a u v) : Pair a u v := by
  cases p with
  | host => exact hosts
  | sibling => exact sibling
  | probe is t => exact probe_pair is t

variable {Γ : Ctx}

def Allowed (e f : Assignment Marks Γ) :=
  ∀ {a} (j : Var Γ a), Access a (e j) (f j)

theorem blocked (t : Tm Γ A) {e f : Assignment Marks Γ} (h : Allowed e f) :
    Block 0 (eval muted e t) (eval muted f t) :=
  relate (C := muted) (S := Block) t (fun a _ => dim_pair a) e f (fun j => access (h j))

/-- Only equality of the two reports is required. -/
def Through (t : Tm [] Want) :=
  ∃ Γ, ∃ (e f : Assignment Marks Γ) (u : Tm Γ A), Allowed e f ∧
    report t true = eval muted e u ∧ report t false = eval muted f u

theorem cannot {t : Tm [] Want} (v : Exact t) (p : Through t) : False := by
  obtain ⟨_,_,_,u,h,x,y⟩ := p
  exact (blocked u h).2 (x.symm.trans v.1) (y.symm.trans v.2)

end Matching.Twin.GroundProbe
