import SideSlot

namespace Matching.Side

open Ground (expense)
open Visit (size positive both_sizes Valid Route Reserve)
open Matching.Callback (Batch blockFee)

/-- The head condition is for variables only. At constants,
check the variables their arguments can introduce. -/
def slots : Ty → Bool
  | .atom _ => true
  | a ⇒ b => check false a && slots b

structure Scope (A : Sig) (R : Nat) (Γ : Ctx) : Prop where
  names : ∀ a ∈ Γ, a.order ≤ R ∧ check true a = true
  symbols : ∀ a j, Allowed A a j → a.order ≤ R ∧ slots a = true

variable {Γ : Ctx} {A : Sig} {R : Nat} {a b : Ty} {t : Tm Γ b} {x : Tm Γ a}

theorem slots_of_head (p : check true a = true) : slots a = true := by
  induction a with
  | atom => rfl
  | arr a b _ ih =>
    obtain ⟨_,h,q⟩ := check_arr.mp p
    exact (Bool.and_eq_true _ _).mpr ⟨h,ih q⟩

theorem Scope.fresh (p : Scope A R Γ) (h : a.order ≤ R) (g : check true a = true) :
    Scope A R (a :: Γ) :=
  ⟨fun _ m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ And.intro h g) (p.names _),p.symbols⟩

theorem Scope.head (p : Scope A R Γ) (l : Head t) (v : Uses A t) :
    (initial t).order ≤ R ∧ (literal t = false → Good (initial t)) ∧ slots b = true := by
  induction t with
  | var j =>
    obtain ⟨h,e⟩ := p.names _ j.mem
    exact ⟨h,fun _ => checked e,slots_of_head e⟩
  | con j =>
    obtain ⟨h,e⟩ := p.symbols _ _ v
    exact ⟨h,(by intro w; cases w),e⟩
  | lam => cases l
  | app _ _ ih _ =>
    obtain ⟨h,e,y⟩ := ih p (Visit.parts (q := false) l).1 v.1
    exact ⟨h,e,((Bool.and_eq_true _ _).mp y).2⟩

theorem Select.slots (p : Select x t) (h : Scope A R Γ) (l : Head t) (v : Uses A t) :
    check false a = true := by
  induction p with
  | right => exact ((Bool.and_eq_true _ _).mp (h.head (Visit.parts (q := false) l).1 v.1).2.2).1
  | left _ _ ih => exact ih (Visit.parts (q := false) l).1 v.1

theorem Select.smaller (p : Select x t) : sizeOf x < sizeOf t := by
  induction p with
  | right => simp only [Tm.app.sizeOf_spec]; omega
  | left _ _ ih => simp only [Tm.app.sizeOf_spec]; omega

end Matching.Side
