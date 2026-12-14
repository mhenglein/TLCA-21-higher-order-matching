import VisitActual

namespace Matching.Visit

open TraceCut (Trial)
open Matching.Callback (Matches Labels onTrial)
open StretchOps (Keep Succeeds Inputs)
open Saturation (Form)

def Fixed (Γ : Ctx) : Labels Γ := fun _ => .rigid _

theorem regular (p : Trial Γ) : Inputs (Fixed Γ) 0 (onTrial p) :=
  ⟨fun _ => Matching.Callback.trusted_names _ _ _,fun _ => Matching.Callback.twins _ false,
    fun _ => trivial⟩

/-- Minimal for positive replacements, with a separate trial
at each assignment. No leading callback hypothesis is used. -/
def Best (F : Frame) (A : Sig) (q : Bool) (t : Tm Γ a) :=
  ∀ u, Form u q → Uses A u → Keep F (Fixed Γ) t u → size t ≤ size u

variable {Γ : Ctx} {F : Frame} {A : Sig} {q : Bool} {i : Nat} {a b : Ty}
  {t : Tm Γ a} {f : Tm Γ (a ⇒ b)} {u : Tm (a :: Γ) b}

theorem Minimum.best {ps : List (Trial Γ)} {w : Tm Γ (.atom i)}
    (h : Minimum A ps w) (s : ∀ p ∈ ps, Succeeds F w p) : Best F A true w :=
  fun v l g k => h v l g (fun p m => k.test (regular p) (s _ m))

theorem Best.under (h : Best F A true (.lam u)) : Best F A true u := by
  intro w l g y
  apply h (.lam w) (Long.lam l) g
  apply Keep.lam
  exact fun p _ => y p (regular p)

theorem Best.first (h : Best F A q (.app f t)) (l : Form (.app f t) q) (g : Uses A t) :
    Best F A false f := by
  intro w r y k
  have z := h _ (unite l r (parts l).2) ⟨y,g⟩ (k.app (.self _ _ _))
  rw [both_sizes,both_sizes] at z
  exact Nat.le_of_add_le_add_right z

theorem Best.second (h : Best F A q (.app f t)) (l : Form (.app f t) q) (g : Uses A f) :
    Best F A true t := by
  intro w r y k
  have z := h _ (unite l (parts l).1 r) ⟨g,y⟩ ((Keep.self _ _ _).app k)
  rw [both_sizes,both_sizes] at z
  exact Nat.le_of_add_le_add_left z

end Matching.Visit
