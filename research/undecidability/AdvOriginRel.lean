import AdvOriginForget

/-! A logical relation with an unlimited supply of shared marks.
    The top world permits arbitrary semantic arguments, so on pure
    data types the relation implies actual function-space equality. -/
namespace Matching.Adversary.Origin

open Trim Arena
open Powers (Model Counts dark black nil)
variable {a b T D : Ty} {Γ Δ : Ctx} {n m j : Nat} {p : Model D → Bool}

abbrev World := Option Nat

def Later : World → World → Prop
  | _, none => True
  | none, some _ => False
  | some i, some j => i ≤ j

variable {w u v : World}

theorem here (w) : Later w w := by cases w <;> simp [Later]

theorem Later.trans (h : Later w u) (k : Later u v) : Later w v := by
  cases w <;> cases u <;> cases v <;> simp only [Later] at *
  all_goals first | trivial | contradiction | omega

def Allowed (p : Model D → Bool) (b : Bool) (w : World) (a : Ty) (x : Model a) :=
  ∀ n, w = some n → Has p b n a x

theorem Allowed.lift {b : Bool} {x : Model a} (h : Allowed p b w a x) (k : Later w u) :
    Allowed p b u a x := by
  rintro m rfl
  cases w with
  | none => contradiction
  | some n => exact (h n rfl).lift k

def Rel (p : Model D → Bool) (w : World) : (a : Ty) → Model a → Model a → Prop
  | .atom i, x, y =>
    if i = 1 then ∀ n, w = some n → ∀ k, y = some k → x = some k else x = y
  | .arr a b, f, g =>
    ∀ z, Later w z → ∀ x y, Allowed p false z a x → Allowed p true z a y →
      Rel p z a x y → Rel p z b (f x) (g y)

theorem Rel.lift {x y : Model a} (h : Rel p w a x y) (k : Later w u) : Rel p u a x y := by
  cases a with
  | atom i =>
    by_cases f : i = 1
    · subst i
      rintro m rfl
      cases w with
      | none => contradiction
      | some n => exact h _ rfl
    · simpa only [Rel,if_neg f] using h
  | arr a b => exact fun _ z => h _ (k.trans z)

theorem black_rel (a) : Rel p w a (black a) (black a) := by
  induction a generalizing w with
  | atom i =>
    by_cases e : i = 1
    · subst i
      exact fun _ _ _ v => nomatch v
    · simp [Rel,e]
  | arr _ _ _ ih => exact fun _ _ _ _ _ _ _ => ih

theorem rel_term (t : Tm Γ a) (e g : Assignment Counts Γ)
    (l : ∀ {b} (i : Var Γ b), Allowed p false w b (e i))
    (r : ∀ {b} (i : Var Γ b), Allowed p true w b (g i))
    (h : ∀ {b} (i : Var Γ b), Rel p w b (e i) (g i)) :
    Rel p w a (eval dark e t) (eval dark g t) := by
  induction t generalizing w with
  | var i => exact h i
  | con => exact black_rel _
  | app _ x f v =>
    exact f e g l r h w (here w) _ _
      (fun m a => has_term x e (fun i => l i m a))
      (fun m a => has_term x g (fun i => r i m a)) (v e g l r h)
  | lam _ ih =>
    intro z k x y b c q
    apply ih (extend x e) (extend y g)
    · intro _ i
      cases i with
      | vz => exact b
      | vs i => exact (l i).lift k
    · intro _ i
      cases i with
      | vz => exact c
      | vs i => exact (r i).lift k
    · intro _ i
      cases i with
      | vz => exact q
      | vs i => exact (h i).lift k

theorem rel_closed (t : Tm [] a) : Rel p w a (eval dark nil t) (eval dark nil t) :=
  rel_term t nil nil (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)

end Matching.Adversary.Origin
