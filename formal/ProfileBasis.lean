import CallCount
import CallFocus
import Expense
import OrderWordDrop

/-! A semantic domain for testing candidate terms. Arguments include all
probes, and are closed under application and evaluation. We also allow
blank heads. No decision procedure for membership is used. -/
namespace Matching.Profile

abbrev Stamp := Ty → Nat → Option Code
abbrev tag (F : Frame) (a : Ty) (p : Option Code) :=
  (F.view a).up (fun _ => p)
abbrev headsOf (F : Frame) (s : Stamp) : Constants F.Base := fun a n => tag F a (s a n)
abbrev printed : Stamp := fun _ n => some (.con n)
abbrev erased : Stamp := fun _ _ => none

inductive Real (F : Frame) : (a : Ty) → F.Value a → Prop
  | symbol (a : Ty) (p : Option Code) : Real F a (tag F a p)
  | term {Γ : Ctx} {a : Ty} (s : Stamp) (t : Tm Γ a) (e : Assignment F.Base Γ)
      (he : ∀ {b} (x : Var Γ b), Real F b (e x)) : Real F a (eval (headsOf F s) e t)

variable {F : Frame} {Γ : Ctx} {a b : Ty}

abbrev In (F : Frame) (e : Assignment F.Base Γ) :=
  ∀ {b} (x : Var Γ b), Real F b (e x)

theorem denoted (F : Frame) (t : Tm Γ a) : Real F a (F.denote t) :=
  .term printed t F.env (fun _ => .symbol _ _)

theorem cons {e : Assignment F.Base Γ} (h : In F e) {x : F.Value a} (q : Real F a x) :
    In F (extend x e) := by
  intro _ j
  cases j with
  | vz => exact q
  | vs i => exact h i

theorem Real.ap {f : F.Value (a ⇒ b)} {x : F.Value a}
    (h : Real F (a ⇒ b) f) (q : Real F a x) : Real F b (f x) :=
  .term printed (.app (.var .vz) (.var (.vs .vz)) : Tm [a ⇒ b,a] b)
    (extend f (extend x F.env)) (cons (cons (e := (F.env (Γ := []))) (fun _ => .symbol _ _) q) h)

abbrev Rule (F : Frame) := (i : Nat) → F.Base i → F.Base i → Prop

def Rel (F : Frame) (R : Rule F) : (a : Ty) → F.Value a → F.Value a → Prop
  | .atom i, x, y => R i x y
  | .arr a b, f, g => ∀ x y, Real F a x → Real F a y → Rel F R a x y → Rel F R b (f x) (g y)

variable {R : Rule F}

theorem through (ok : ∀ a p, Rel F R a (tag F a p) (tag F a p)) (s : Stamp) (t : Tm Γ a)
    (e d : Assignment F.Base Γ) (he : In F e) (hd : In F d)
    (r : ∀ {b} (x : Var Γ b), Rel F R b (e x) (d x)) :
    Rel F R a (eval (headsOf F s) e t) (eval (headsOf F s) d t) := by
  induction t with
  | var x => exact r x
  | con _ => exact ok _ _
  | app f x ihf ihx =>
    have p := ihf e d he hd r
    rw [Rel] at p
    exact p _ _ (.term _ _ _ he) (.term _ _ _ hd) (ihx _ _ he hd r)
  | lam t ih =>
    intro x y u v p
    apply ih _ _ (cons he u) (cons hd v)
    intro _ i
    cases i with
    | vz => exact p
    | vs j => exact r j

theorem Real.self {z : F.Value a} (g : Real F a z)
    (ok : ∀ a p, Rel F R a (tag F a p) (tag F a p)) : Rel F R a z z := by
  induction g with
  | symbol => exact ok _ _
  | term s t e h ih => exact through ok s t _ _ h h ih

end Matching.Profile
