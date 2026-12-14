import ProfileOrder

/-! A value with every originating head erased preserves every
ground invariant containing the blank. The callback can still supply
heads, even when it reenters its caller many times. -/
namespace Matching.Profile

open Star

abbrev Test (F : Frame) := F.Base 0 → Prop

def Stable (F : Frame) (S : Test F) : (a : Ty) → F.Value a → Prop
  | .atom _, x => S x
  | .arr a b, f => ∀ x, Real F a x → Stable F S a x → Stable F S b (f x)

def Pure (F : Frame) (a : Ty) (x : F.Value a) :=
  ∀ S : Test F, S (ground F none) → Stable F S a x

variable {F : Frame} {S : Test F} {a : Ty} {Γ : Ctx}

theorem blank (F : Frame) (a : Ty) : Pure F a (tag F a none) := by
  intro S h
  induction a with
  | atom _ => exact h
  | arr b c _ ih => exact fun _ _ _ => ih

theorem closed (t : Tm Γ a) (e : Assignment F.Base Γ) (h : In F e)
    (k : ∀ {b} (j : Var Γ b), Pure F b (e j)) : Pure F a (eval (headsOf F erased) e t) := by
  intro S hs
  have p : ∀ {b} (j : Var Γ b), Stable F S b (e j) := fun j => k j S hs
  clear k
  induction t with
  | var i => exact p i
  | con _ => exact blank _ _ S hs
  | app f x ihf ihx =>
    have g := ihf e h p
    rw [Stable] at g
    exact g _ (.term erased x e h) (ihx _ h p)
  | lam t ih =>
    intro x hx s
    apply ih _ (cons h hx)
    intro _ j
    cases j with
    | vz => exact s
    | vs i => exact p i

def Callback (i : Nat) : Nat → Ty
  | 0 => .atom i
  | k+1 => U i ⇒ Callback i k

abbrev Relay (i k : Nat) := Callback i k ⇒ Ty.atom i

def fill (F : Frame) (i : Nat) : (k : Nat) → F.Value (Callback i k) → F.Base i
  | 0, x => x
  | k+1, w => fill F i k (w (fun x => x))

def identity (i : Nat) : Tm [] (U i) := .lam (.var .vz)

theorem real_id (F : Frame) (i : Nat) : Real F (U i) (fun x => x) :=
  denoted F (identity i)

theorem fill_real {i k : Nat} {w : F.Value (Callback i k)} (p : Real F (Callback i k) w) :
    Real F (.atom i) (fill F i k w) := by
  induction k with
  | zero => exact p
  | succ k ih => exact ih (p.ap (real_id F i))

variable {R : Rule F} {i k : Nat} {v w : F.Value (Callback i k)}

theorem forward (h : Real F (Callback i k) v) (d : Real F (Callback i k) w)
    (r : Rel F R (Callback i k) v w)
    (step : ∀ g, Real F (U i) g → Stable F S (U i) g → Rel F R (U i) g (fun x => x))
    (take : ∀ x, R i x (fill F i k w) → S x) :
    Stable F S (Callback i k) v := by
  induction k with
  | zero => exact take _ r
  | succ k ih =>
    intro g p q
    exact ih (h.ap p) (d.ap (real_id F i)) (r _ _ p (real_id F i) (step g p q)) take

theorem backward (h : Real F (Callback i k) v) (d : Real F (Callback i k) w)
    (r : Rel F R (Callback i k) v w)
    (step : ∀ g, Real F (U i) g → Stable F S (U i) g → Rel F R (U i) (fun x => x) g)
    (take : ∀ x, R i (fill F i k v) x → S x) :
    Stable F S (Callback i k) w := by
  induction k with
  | zero => exact take _ r
  | succ k ih =>
    intro g p q
    exact ih (h.ap (real_id F i)) (d.ap p) (r _ _ (real_id F i) p (step g p q)) take

end Matching.Profile
