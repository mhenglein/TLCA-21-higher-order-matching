import SideBatch

namespace Matching.Side

open Visibility
open Matching.Callback (Batch)
open StretchOps (obs)
open Saturation (Form)

/-- A fixed head with arbitrary safe argument changes. -/
inductive Spine (r : Nat) (Γ : Ctx) : {a : Ty} → Batch Γ a → Prop
  | name {a : Ty} (j : Var Γ a) : Spine r Γ (fun _ => .var j)
  | con (a : Ty) (j : Nat) : Spine r Γ (a := a) (fun _ => .con j)
  | app {a b} {X : Batch Γ (a ⇒ b)} {Y : Batch Γ a} :
      Spine r Γ X → Steady r Y → Spine r Γ (fun k => .app (X k) (Y k))

variable {Γ : Ctx} {a : Ty} {r n : Nat} {e : Envs Γ} {X : Batch Γ a}

theorem spine (r : Nat) {t : Tm Γ a} (h : Head t) : Spine r Γ (fun _ => t) := by
  induction t with
  | var j => exact .name j
  | con j => exact .con _ _
  | app _ _ ih _ => exact .app (ih (Visit.parts (q := false) h).1) (steady _ _)
  | lam => cases h

theorem Spine.bare (h : Spine r Γ X) (p : Static r e)
    (l : literal (X (some n)) = true) : Bare a (obs e X) := by
  induction h with
  | name => cases l
  | con => exact bare_const _ _
  | @app a b X Y _ y ih => exact bare_app (ih l) ((safe_reads_bare _).1 _ (y e p))

theorem Spine.compare (h : Spine r Γ X) (p : Static r e)
    (l : r ≤ (initial (X (some n))).order) (s : unary (initial (X (some n))) = true) :
    unary a = true ∧ Compare a.result n a (obs e X)
      (eval rigid (e (some n)) (patch (X (some n)))) := by
  induction h with
  | name j => exact ⟨s,p.compare j l⟩
  | con a j => exact ⟨s,base (bare_const _ _) _⟩
  | @app a b X Y _ y ih =>
    obtain ⟨z,k⟩ := ih l s
    obtain ⟨u,v⟩ := unary_arr z
    refine ⟨v,?_⟩
    rw [patch_app,eval]
    apply k.2
    split
    · next h =>
      have j : Uniform b.result a := by
        have m := uniform b.result a.arity
        rwa [← u h] at m
      exact keep j (y e p)
    · next h => exact away h (y e p) _

end Matching.Side
