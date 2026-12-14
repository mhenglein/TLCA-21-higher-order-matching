import RelayTree

/-! The plan can be evaluated twice under any compatible assignments.
In particular we can paint its calls independently. -/
namespace Matching.Relay

open Profile (Callback)
open Star (U)

abbrev Palette (i k : Nat) := Path → Image (Callback i k)
def expose {i k : Nat} (w : Palette i k) (p : Paint) : Calls i k := fun l => w l p

variable {i k : Nat} {R : Rule}

theorem put_rel {e g : Nat → Cell} (h : ∀ n, R (e n) (g n))
    {x y : Cell} (p : R x y) (d j : Nat) : R (put e d x j) (put g d y j) := by
  by_cases l : j = d
  · simpa [put,l] using p
  · simpa [put,l] using h j

theorem visit_rel (t : Plan) {v w : Calls i k} (r : R hole hole)
    (z : ∀ l, Rel R (Callback i k) (v l) (w l)) (l : Path) (d : Nat)
    {e g : Nat → Cell} (h : ∀ j, R (e j) (g j)) :
    R (visit v t l d e) (visit w t l d g) := by
  induction t generalizing l d e g with
  | dead => exact r
  | param j => exact h j
  | call b ih =>
    rw [at_call,at_call]
    apply feed_rel (z l)
    intro j x y q
    change R (unary _ _) (unary _ _)
    erw [at_kid,at_kid]
    exact ih j _ _ (put_rel h q _)

abbrev Names (i : Nat) := Nat → Image (.atom i)

theorem branch_real (w : Palette i k) (h : ∀ l, Real (Callback i k) (w l))
    (t : Plan) (l : Path) (d : Nat) (e : Names i)
    (v : ∀ j, Real (.atom i) (e j)) :
    Real (U i) (fun p => branch (expose w p) t l d (fun j => e j p)) := by
  intro R p q no yes x y z
  change R (unary _ _) (unary _ _)
  erw [at_branch,at_branch]
  exact visit_rel t no (fun b => h b R p q no yes) l (d+1)
    (put_rel (fun j => v j R p q no yes) z _)

def recolor (w : Image (Callback i k)) (p : Paint) : Palette i k :=
  fun l => paint w (mark l ∘ p)

def copies (w : Image (Callback i k)) (p : Paint) : Calls i k :=
  fun l => w (mark l ∘ p)

theorem child_real {w : Image (Callback i k)} (h : Real (Callback i k) w) (p : Paint)
    (t : Plan) (l : Path) (d : Nat) :
    Real (U i) (fun q => branch (expose (recolor w p) q) t l d clearEnv) :=
  branch_real _ (fun _ => h.painted _) t l d (fun _ _ => hole) (fun _ => .void _)

theorem erases {w : Image (Callback i k)} (h : Real (Callback i k) w)
    (p : Paint) (t : Plan) (l : Path) (d : Nat) :
    wash (visit (copies w p) t l d clearEnv) = visit (fun _ => w p) t l d clearEnv :=
  visit_rel (R := Washed) t rfl (fun a => h.wash p a) l d (fun _ => rfl)

end Matching.Relay
