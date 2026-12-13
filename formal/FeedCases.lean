import FeedCheck
import Reentry

/-! The round trip recognizes the repeated bound call from §17,
    and gives both answers on a family with two uses at one atom. -/
namespace Matching.RepeatedFeed.Cases
open Examples Counting Demand

def simple : Tm [R] A := .app (.var .vz) (ident A _)
def once : Tm [Y] A := .app (.var .vz) Reentry.again

theorem at_identity : Conv once (raise simple 1) := conv_iff.mpr rfl

theorem accepted : accepts A A A 1 once = true :=
  (accepts_iff _ _ _ _ _).mpr ⟨simple,at_identity⟩

theorem contrast : accepts A A A 1 once = true ∧
    ∀ k, guard Reentry.problem k = false := ⟨accepted,Reentry.rejected⟩

theorem all_targets (u : Tm [] A) :
    solve simple u = true ↔ Solvable (Focus.problem once u) := by
  refine (decision simple u 1).trans ?_
  exact ⟨fun ⟨σ,s⟩ => ⟨σ,(at_identity.subst σ).trans s⟩,
    fun ⟨σ,s⟩ => ⟨σ,(at_identity.symm.subst σ).trans s⟩⟩

def small (fixed : Bool) : Tm [R] D :=
  .lam (.app (.app (.con 5 : Tm _ Binary)
    (.app (.var (.vs .vz)) (ident A _)))
    (.app (.var (.vs .vz)) (.lam (if fixed then .con 0 else .var (.vs .vz)))))

def target : Tm [] D := .lam (.app (.app (.con 5 : Tm _ Binary) (.con 0)) (.var .vz))

def second : Constants carrier
  | .atom 0 ⇒ .atom 0 ⇒ .atom 0, _ => fun _ y => y
  | b, _ => zeroVal b

theorem small_iff (fixed : Bool) : Solvable (Focus.problem (small fixed) target) ↔
    fixed = false := by
  cases fixed with
  | false => exact iff_of_true ⟨push witness empty,conv_iff.mpr rfl⟩ rfl
  | true =>
    refine iff_of_false ?_ (by decide)
    rintro ⟨σ,h⟩
    let e : Assignment carrier [] := fun j => nomatch j
    have z := h.semantic second e
    change eval second e (sub σ (small true)) = eval second e target at z
    erw [eval_sub] at z
    have l := congrFun z false
    have r := congrFun z true
    exact Bool.false_ne_true (l.symm.trans r)

def large (n : Nat) (fixed : Bool) := raise (small fixed) n

theorem answers (n : Nat) (fixed : Bool) :
    accepts A A A n (large n fixed) = true ∧
    (Solvable (Focus.problem (large n fixed) target) ↔ fixed = false) ∧
    solve (small fixed) target = !fixed := by
  have e := (equivalent (small fixed) target n).trans (small_iff fixed)
  exact ⟨(accepts_iff _ _ _ _ _).mpr ⟨small fixed,.refl _⟩,e,
    Bool.eq_iff_iff.mpr (((decision _ _ n).trans e).trans (by cases fixed <;> decide))⟩

def ignored : Tm [Y] A := .app (.var .vz) (.lam (.con 0))

theorem limited : accepts A A A 1 ignored = false ∧
    Solvable (Focus.problem ignored (.con 0)) :=
  ⟨rfl,push (.lam (.con 0)) empty,conv_iff.mpr rfl⟩

end Matching.RepeatedFeed.Cases
