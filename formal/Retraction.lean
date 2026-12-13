import Search

namespace Matching

def ident (a : Ty) (Γ : Ctx) : Tm Γ (a ⇒ a) := .lam (.var .vz)

def composite {Γ : Ctx} {a b : Ty} (g : Tm Γ (b ⇒ a)) (f : Tm Γ (a ⇒ b)) :
    Tm Γ (a ⇒ a) :=
  .lam (.app (ren shift g) (.app (ren shift f) (.var .vz)))

/-- TLCA's ambient environment is existential. There is no requirement
    that the two maps are combinators in the empty, constant-free calculus. -/
def Retract (a b : Ty) := ∃ (Γ : Ctx) (f : Tm Γ (a ⇒ b)) (g : Tm Γ (b ⇒ a)),
    Conv (composite g f) (ident a Γ)

def retractProblem (a b : Ty) : Problem where
  unknowns := [b ⇒ a, a ⇒ b]
  result := a ⇒ a
  lhs := .lam (.app (.var (.vs .vz)) (.app (.var (.vs (.vs .vz))) (.var .vz)))
  rhs := ident a []

theorem retract_iff (a b : Ty) : Retract a b ↔ Solvable (retractProblem a b) := by
  rw [← open_iff]
  constructor
  · rintro ⟨Γ,f,g,h⟩
    exact ⟨Γ,push g (push f empty),h⟩
  · rintro ⟨Γ,σ,h⟩
    exact ⟨Γ,σ (.vs .vz),σ .vz,h⟩

/-- All atoms have a default value. Only atom zero needs two elements. -/
def carrier : Nat → Type
  | 0 => Bool
  | _+1 => Unit

def zeroVal : (a : Ty) → Val carrier a
  | .atom 0 => false
  | .atom (_+1) => ()
  | .arr _ b => fun _ => zeroVal b

def allZero : Constants carrier := fun a _ => zeroVal a

theorem distinct_atoms : ¬ Retract (.atom 0) (.atom 1) := by
  rintro ⟨Γ,f,g,h⟩
  let e : Assignment carrier Γ := fun {a} _ => zeroVal a
  have q := h.semantic allZero e
  have h0 := congrFun q false
  have h1 := congrFun q true
  simp only [composite, ident, eval, eval_ren, extend, shift] at h0 h1
  have same : (eval allZero e f) false = (eval allZero e f) true :=
    Subsingleton.elim (α := Unit) _ _
  change (eval allZero e g) ((eval allZero e f) false) = false at h0
  change (eval allZero e g) ((eval allZero e f) true) = true at h1
  rw [same] at h0
  exact Bool.false_ne_true (h0.symm.trans h1)

theorem self (a : Ty) : Retract a a := by
  refine ⟨[],ident a [],ident a [],?_⟩
  have k := Conv.beta (Tm.var (.vz : Var (a :: a :: []) a))
    (Tm.var (.vz : Var [a] a))
  exact .lam ((Conv.app (Conv.refl _) k).trans k)

/-- The witnesses obtained by projecting past a different atom use a spare
    at that second atom. Equivalently the decoder could use a parameter. -/
def encoder (a b : Ty) : Tm [] (a ⇒ b ⇒ a) := .lam (.lam (.var (.vs .vz)))
def decoder (a b : Ty) : Tm [] ((b ⇒ a) ⇒ a) := .lam (.app (.var .vz) (.con 0))

theorem projection (a b : Ty) : Retract a (b ⇒ a) := by
  refine ⟨[],encoder a b,decoder a b,check_iff.mp ?_⟩
  rw [check,decide_eq_true_eq]
  rfl

end Matching
