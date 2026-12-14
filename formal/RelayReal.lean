import RelayDraw

/-! Generated interpretations remain generated under application
and arbitrary relabelling of their external heads. -/
namespace Matching.Relay

def emptyPoint : (a : Ty) → Point a
  | .atom _ => ⟨none,fun _ => .con 0⟩
  | .arr _ b => ⟨fun _ => (emptyPoint b).1,fun _ => (emptyPoint b).2⟩

def origin (a : Ty) (s : Spine) (l : Ink) : Image a :=
  fun p => up a (some (dot (p l)),s)

def symbols : Kit Image := fun a i => origin a (fun _ => .con i) []
def blanks : Kit Image := fun a _ _ => emptyPoint a

variable {Γ : Ctx} {a b : Ty} {u : Image a} {f : Image (a ⇒ b)}

abbrev Rule := Cell → Cell → Prop

def Rel (R : Rule) : (a : Ty) → Point a → Point a → Prop
  | .atom _, x, y => R x y
  | .arr a b, g, h => ∀ x y, Rel R a x y → Rel R b (applyAt g x) (applyAt h y)

variable {R : Rule}

theorem along {C D : Kit Point} (p : ∀ b j, Rel R b (C b j) (D b j)) (t : Tm Γ a)
    (e g : Staff Γ) (d : Nat) (q : ∀ {b} (x : Var Γ b) k, Rel R b (e x k) (g x k)) :
    Rel R a (draw C e d t) (draw D g d t) := by
  induction t generalizing d with
  | var j => exact q j d
  | con j => exact p _ j
  | app _ _ l k =>
    have h := l e g d q
    rw [Rel] at h
    exact h _ _ (k _ _ (d+1) q)
  | lam t ih =>
    intro x y r
    rw [draw_lam,draw_lam]
    apply ih
    intro _ i k
    cases i with
    | vz => exact r
    | vs j => exact q j k

theorem empty_rel (p : R (none,fun _ => .con 0) (none,fun _ => .con 0)) (a : Ty) :
    Rel R a (emptyPoint a) (emptyPoint a) := by
  induction a with
  | atom => exact p
  | arr _ _ _ ih => exact fun _ _ _ => ih

def Real (a : Ty) (u : Image a) :=
  ∀ (R : Rule) (p q : Paint),
    R (none,fun _ => .con 0) (none,fun _ => .con 0) →
    (∀ b s j, Rel R b (origin b s j p) (origin b s j q)) → Rel R a (u p) (u q)

theorem Real.name (a : Ty) (s : Spine) (l : Ink) : Real a (origin a s l) :=
  fun _ _ _ _ yes => yes a s l

theorem Real.void (a : Ty) : Real a (fun _ => emptyPoint a) :=
  fun _ _ _ no _ => empty_rel no _

theorem Real.term (C : Kit Image) (e : Deck Γ) (d : Nat) (t : Tm Γ a)
    (r : ∀ b j, Real b (C b j)) (h : ∀ {b} (x : Var Γ b) k, Real b (e x k)) :
    Real a (run C e d t) := by
  intro R p q no yes
  exact along (C := on C p) (D := on C q) (fun b j => r b j R p q no yes) t
    (atInk e p) (atInk e q) d (fun x k => h x k R p q no yes)

theorem named (a : Ty) (i : Nat) : Real a (symbols a i) := .name _ _ _
theorem off (a : Ty) (i : Nat) : Real a (blanks a i) := .void _

abbrev From (e : Deck Γ) := ∀ {b} (x : Var Γ b) k, Real b (e x k)
def nil : Deck [] := fun j => nomatch j

theorem none_in : From nil := by intro _ j; cases j

theorem extend_from {e : Deck Γ} (h : From e) (q : Real a u) : From (pushIn e u) := by
  intro _ j k
  cases j with
  | vz => exact q
  | vs i => exact h i k

theorem Real.ap (r : Real (a ⇒ b) f) (s : Real a u) : Real b (use f u) :=
  fun R p q no yes => r R p q no yes _ _ (s R p q no yes)

theorem Real.painted (r : Real a u) (s : Paint) : Real a (paint u s) :=
  fun R p q no yes => r R (p ∘ s) (q ∘ s) no (fun b t j => yes b t (s j))

theorem Real.compare (h : Real a u) (p q : Paint)
    (no : R (none,fun _ => .con 0) (none,fun _ => .con 0))
    (yes : ∀ a s j, Rel R a (origin a s j p) (origin a s j q)) : Rel R a (u p) (u q) := by
  exact h R p q no yes

end Matching.Relay
