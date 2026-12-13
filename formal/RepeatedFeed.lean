import Sections

/-! A repeated use of a bound function can sometimes be undone.
    The types are simple. The same decoder serves at every occurrence. -/
namespace Matching.RepeatedFeed
open Sections

variable {Γ : Ctx} {a b c t : Ty}

abbrev next (a b : Ty) := (a ⇒ b) ⇒ b
abbrev op (a b c : Ty) := (a ⇒ b) ⇒ c

def send (a b : Ty) : Tm Γ ((a ⇒ b) ⇒ next a b ⇒ b) :=
  .lam (.lam (.app (.var .vz)
    (.lam (.app (.var (.vs .vz)) (.var (.vs (.vs .vz)))))))

def get (a b : Ty) : Tm Γ ((next a b ⇒ b) ⇒ a ⇒ b) :=
  .lam (.lam (.app (.var (.vs .vz)) (.lam (.app (.var .vz) (.var (.vs .vz))))))

theorem retract (a b : Ty) : Retract (a ⇒ b) (next a b ⇒ b) :=
  ⟨[],send a b,get a b,conv_iff.mpr rfl⟩

def applyTo (a b c : Ty) : Tm [op (next a b) b c] (op a b c) :=
  .lam (.app (.var (.vs .vz)) (.app (send a b) (.var .vz)))

def restore (a b c : Ty) : Tm [op a b c] (op (next a b) b c) :=
  .lam (.app (.var (.vs .vz)) (.app (get a b) (.var .vz)))

theorem section_exists (a b c : Ty) : HasSection (applyTo a b c) :=
  ⟨push (restore a b c) empty,conv_iff.mpr rfl⟩

def higher (a b : Ty) : Nat → Ty
  | 0 => a
  | n+1 => next (higher a b n) b

def raise (q : Tm [op a b c] t) : (n : Nat) → Tm [op (higher a b n) b c] t
  | 0 => q
  | n+1 => fill (applyTo (higher a b n) b c) (raise q n)

theorem equivalent (q : Tm [op a b c] t) (u : Tm [] t) (n : Nat) :
    Solvable (Focus.problem (raise q n) u) ↔ Solvable (Focus.problem q u) := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    exact (universal (section_exists (higher a b n) b c) (raise q n) u).trans ih

theorem order (i j k n : Nat) :
    (op (higher (.atom i) (.atom j) n) (.atom j) (.atom k)).order = 2*n+3 := by
  have d : (higher (.atom i) (.atom j) n).order = 2*n+1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [higher,next,Ty.order]; omega
  simp only [Ty.order]
  omega

def solve {i j k : Nat} (q : Tm [op (.atom i) (.atom j) (.atom k)] t) (u : Tm [] t) :=
  solveThird (Focus.problem q u)

theorem decision {i j k : Nat} (q : Tm [op (.atom i) (.atom j) (.atom k)] t)
    (u : Tm [] t) (n : Nat) :
    solve q u = true ↔ Solvable (Focus.problem (raise q n) u) := by
  refine (solveThird_iff (P := Focus.problem q u) ?_).trans (equivalent q u n).symm
  intro x h
  change x ∈ [op (.atom i) (.atom j) (.atom k)] at h
  rw [List.mem_singleton.mp h]
  exact Nat.le_refl _

end Matching.RepeatedFeed
