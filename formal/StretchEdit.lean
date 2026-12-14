import StretchPlan

namespace Matching.StretchOps

open Callback
open CompleteHead (Clean)

def atom : Ty → Bool
  | .atom _ => true
  | _ ⇒ _ => false

def choose (k : Mode) (n : Nat) (v : Option (Tm Γ a)) (x : Var Γ a) :=
  if k = some n then v.getD (.var x) else .var x

def finish (k : Mode) (n : Nat) (q : Bool) : {a : Ty} → Tm Γ a → Tm Γ a
  | .atom _, t => if k = some n ∧ q = true then .con 0 else t
  | _ ⇒ _, t => t

/-- Edit one layer on all branches. At a rigid head the edit can
wait for the last argument. At a marked parameter it is made on
the variable itself, using its designated open replacement. -/
def edit (k : Mode) : {Γ : Ctx} → {a : Ty} → Labels Γ → Plan Γ → Nat → Tm Γ a → Tm Γ a
  | _, _, _, R, n, .var x => choose k n (R x) x
  | _, _, _, _, _, .con i => .con i
  | _, a ⇒ _, B, R, n, .lam t => .lam (edit k (under B a) (nextPlan R a) n t)
  | _, _, B, R, n, .app f t => finish k n (hard B R f)
      (.app (edit k B R n f) (edit k B R (n + (stops B f).toNat) t))

variable {Γ : Ctx} {a b : Ty} {R : Plan Γ} {A : Sig} {B : Labels Γ}
  {n : Nat} {q : Bool} {t : Tm Γ a} {k : Mode}

theorem uncut (B : Labels Γ) (R : Plan Γ) (n : Nat) (t : Tm Γ a) : edit none B R n t = t := by
  induction t generalizing n with
  | var | con => rfl
  | lam _ ih => rw [edit,ih]
  | @app Γ a b f t ih iu => rw [edit,ih,iu]; cases b <;> rfl

theorem clean_finish (v : Clean A q t) (l : Bool) : Clean A q (finish k n l t) := by
  cases a with
  | arr => exact v
  | atom =>
    rw [finish]
    split
    · exact ⟨.inr ⟨_,rfl⟩,.inr ⟨_,rfl,rfl⟩⟩
    · exact v

theorem clean_edit (p : Prepared A R) (g : Clean A q t) (k : Mode) (n : Nat) :
    Clean A q (edit k B R n t) := by
  induction t generalizing q n with
  | var x =>
    rw [edit,choose]
    split
    · cases h : R x with
      | none => exact g
      | some t =>
        have v := p x t h
        rcases g.1 with rfl | ⟨_,rfl⟩
        · exact v
        · exact ⟨CompleteHead.at_atom v.1,v.2⟩
    · exact g
  | con => exact g
  | lam _ ih => exact ih (q := true) (B := under B _) (p.more _) g n
  | app _ _ ih iu =>
    apply clean_finish
    have u := ih (B := B) (q := false) p ⟨g.1.2.1,g.2.1⟩ n
    exact ⟨⟨g.1.1,u.1,(iu (B := B) (q := true) p ⟨g.1.2.2,g.2.2⟩ _).1⟩,u.2,
      (iu (B := B) (q := true) p ⟨g.1.2.2,g.2.2⟩ _).2⟩

end Matching.StretchOps
