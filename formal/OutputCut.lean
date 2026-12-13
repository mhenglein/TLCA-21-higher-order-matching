import Blanks

/-! A scope observes the entire left-hand side with a single syntax
    occurrence open for replacement. The component is still shared by
    all occurrences of its unknown. -/
namespace Matching.Frontier
open TargetAlphabet

variable {Γ Δ : Ctx} {a b : Ty} {j : Nat} {K : Sig} {P : Problem}

def put : {Γ : Ctx} → {a : Ty} → Sub Γ [] → Var Γ a → Tm [] a → Sub Γ []
  | _ :: _, _, σ, .vz, t => push t (fun i => σ (.vs i))
  | _ :: _, _, σ, .vs x, t => push (σ .vz) (put (fun i => σ (.vs i)) x t)

theorem put_self (σ : Sub Γ []) (x : Var Γ a) : @put Γ a σ x (σ x) = @σ := by
  induction x with
  | vz =>
    funext _ i
    cases i <;> rfl
  | vs x ih =>
    have m := ih (fun i => σ (.vs i))
    funext b i
    cases i with
    | vz => rfl
    | vs i => exact congrFun (congrFun m b) i

theorem put_below {t u : Tm [] a} (h : Below j t u) (σ : Sub Γ []) (x : Var Γ a)
    (i : Var Γ b) : Below j (put σ x t i) (put σ x u i) := by
  induction x generalizing b with
  | vz => cases i with
    | vz => exact h
    | vs => exact self _ _
  | vs x ih => cases i with
    | vz => exact self _ _
    | vs i => exact ih h (fun i => σ (.vs i)) i

theorem put_conv {t u : Tm [] a} (h : Conv t u) (σ : Sub Γ []) (x : Var Γ a)
    (i : Var Γ b) : Conv (put σ x t i) (put σ x u i) := by
  induction x generalizing b with
  | vz => cases i with
    | vz => exact h
    | vs => exact .refl _
  | vs x ih => cases i with
    | vz => exact .refl _
    | vs i => exact ih h (fun i => σ (.vs i)) i

structure Scope (K : Sig) (Γ : Ctx) (a : Ty) where
  see : Tm Γ a → Code
  move : ∀ {t u}, Below (marker K) t u → Fills (marker K) (see t) (see u)
  congr : ∀ {t u}, Conv t u → see t = see u

def alphabet (P : Problem) := symbols (Exposure.normal P.rhs)

def focus (P : Problem) (σ : Candidate P) (x : Var P.unknowns a) :
    Scope (alphabet P) [] a where
  see t := nf (sub (put σ x t) P.lhs)
  move h := compare_sub (put_below h σ x) P.lhs
  congr h := Conv.same_nf (sub_congr P.lhs _ _ (put_conv h σ x))

theorem at_solution {σ : Candidate P} (s : Solves P σ) (x : Var P.unknowns a) :
    (focus P σ x).see (σ x) = nf P.rhs := by
  change nf (sub (put σ x (σ x)) P.lhs) = _
  rw [put_self]
  exact s.same_nf

namespace Scope

def under (C : Scope K Γ (a ⇒ b)) : Scope K (a :: Γ) b where
  see t := C.see (.lam t)
  move h := C.move (abstracted h)
  congr h := C.congr (.lam h)

def left (C : Scope K Γ b) (u : Tm Γ a) : Scope K Γ (a ⇒ b) where
  see f := C.see (.app f u)
  move h := C.move (ap h (self _ u))
  congr h := C.congr (.app h (.refl _))

def right (C : Scope K Γ b) (f : Tm Γ (a ⇒ b)) : Scope K Γ a where
  see u := C.see (.app f u)
  move h := C.move (ap (self _ f) h)
  congr h := C.congr (.app (.refl _) h)

def cut (C : Scope K Γ a) := C.see (stop K Γ a)
def rank (C : Scope K Γ a) := score (marker K) C.cut

theorem to_full (C : Scope K Γ a) (t : Tm Γ a) :
    Fills (marker K) C.cut (C.see t) := C.move (least _ _)

theorem under_same (C : Scope K Γ (a ⇒ b)) : C.under.cut = C.cut := rfl

theorem left_same (C : Scope K Γ b) (u : Tm Γ a) : (C.left u).cut = C.cut := by
  have h := Conv.beta (stop K (a :: Γ) b) u
  rw [TargetAlphabet.closed] at h
  exact C.congr h

theorem next (C : Scope K Γ b) (f : Tm Γ (a ⇒ b)) :
    Fills (marker K) C.cut (C.right f).cut := C.to_full _

theorem advance (C : Scope K Γ b) (f : Tm Γ (a ⇒ b))
    (p : C.cut ≠ (C.right f).cut) : C.rank < (C.right f).rank := strict (C.next f) p

end Scope

end Matching.Frontier
