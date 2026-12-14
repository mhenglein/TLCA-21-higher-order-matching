import AdvProblem

/-! A syntax-only certificate for a constant-free term using atoms 0
and 1. In a two-atom context it suffices to check the binder types.
The stronger statement checks the type of every subterm as well. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}


def Two : Ty → Prop
  | .atom i => i ≤ 1
  | .arr a b => Two a ∧ Two b

def Bare : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, _, .var _ => True
  | _, _, .con _ => False
  | _, _, .app f t => Bare f ∧ Bare t
  | _, _, @Tm.lam a _ _ t => Two a ∧ Bare t

def AllTwo : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, a, .var _ => Two a
  | _, _, .con _ => False
  | _, b, .app f t => Two b ∧ AllTwo f ∧ AllTwo t
  | _, _, @Tm.lam a _ b t => Two (a ⇒ b) ∧ AllTwo t

def ContextTwo (Γ : Ctx) := ∀ {a : Ty}, Var Γ a → Two a

theorem two_type {t : Tm Γ a} (h : AllTwo t) : Two a := by
  cases t with
  | var => exact h
  | con => exact False.elim h
  | app | lam => exact h.1

theorem all_two {t : Tm Γ a} (h : Bare t) (g : ContextTwo Γ) : AllTwo t := by
  induction t with
  | var i => exact g i
  | con => exact False.elim h
  | app f x ih k =>
    have l := ih h.1 g
    exact ⟨(two_type l).2,l,k h.2 g⟩
  | lam _ ih =>
    have l := ih h.2 (by
      intro b i
      cases i with
      | vz => exact h.1
      | vs j => exact g j)
    exact ⟨⟨h.1,two_type l⟩,l⟩

theorem no_symbol {t : Tm Γ a} (h : Bare t) : symbols t = [] := by
  induction t with
  | var => rfl
  | con => exact False.elim h
  | app _ _ l r => rw [symbols,l h.1,r h.2]; rfl
  | lam _ l => exact l h.2

theorem bare_ren {t : Tm Γ a} (h : Bare t) (ρ : Ren Γ Δ) : Bare (ren ρ t) := by
  induction t generalizing Δ with
  | var => trivial
  | con => exact False.elim h
  | app _ _ l r => exact ⟨l h.1 ρ,r h.2 ρ⟩
  | lam _ l => exact ⟨h.1,l h.2 (rlift ρ)⟩

theorem bare_sub {t : Tm Γ a} (h : Bare t) {σ : Sub Γ Δ}
    (g : ∀ {b} (i : Var Γ b), Bare (σ i)) : Bare (sub σ t) := by
  induction t generalizing Δ with
  | var i => exact g i
  | con => exact False.elim h
  | app _ _ l r => exact ⟨l h.1 g,r h.2 g⟩
  | lam _ l =>
    refine ⟨h.1,l h.2 ?_⟩
    intro b i
    cases i with
    | vz => trivial
    | vs j => exact bare_ren (g j) shift

theorem two_o : Two o := Nat.zero_le _
theorem two_ans : Two Ans := Nat.le_refl _
theorem two_U : Two U := ⟨two_o,two_o⟩
theorem two_C : Two C := ⟨two_U,two_U⟩
theorem two_A : Two A := ⟨two_C,two_C⟩
theorem two_obs : Two Obs := ⟨two_A,two_ans⟩
theorem two_out : Two Out := ⟨two_obs,two_ans⟩

theorem two_box (d) : Two (Box d) := by
  induction d with
  | zero => exact two_C
  | succ _ ih => exact ⟨two_C,ih⟩

theorem two_child (d) : Two (Child (Box d)) := ⟨two_box d,two_box d,two_out⟩
theorem two_step (d) : Two (Step (Box d)) := ⟨two_box d,two_box d,two_child d,two_out⟩
theorem two_halt (d) : Two (Halt (Box d)) := ⟨two_box d,two_out⟩
theorem two_unknown (d) : Two (Unknown d) :=
  ⟨two_box d,two_halt d,two_step d,two_step d,two_step d,two_out⟩

theorem two_target : Two Target := ⟨⟨two_C,two_ans⟩,two_ans⟩
theorem two_bundle (h : Two a) : Two (Bundle a) :=
  ⟨⟨h,two_ans,two_ans⟩,two_ans,two_ans⟩

end Matching.Adversary.Arena.Code
