import AdvBare

/-! Pure arithmetic, the wrapper and the register constructor. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}


theorem bare_word {f : Tm Γ U} {x : Tm Γ o} (h : Bare f) (k : Bare x) (n) :
    Bare (Powers.word f x n) := by
  induction n with
  | zero => exact k
  | succ _ l => exact ⟨h,l⟩

theorem bare_numeral (n) : Bare (numeral (Γ := Γ) n) :=
  by refine ⟨two_U,two_o,bare_word ?_ ?_ n⟩ <;> exact True.intro

theorem bare_join {v u : Tm Γ C} (p : Bare v) (q : Bare u) : Bare (Powers.join v u) :=
  ⟨⟨⟨two_C,two_C,two_U,True.intro,True.intro,True.intro⟩,p⟩,q⟩

theorem bare_clean : Bare (cleanTm (Γ := Γ)) :=
  ⟨two_C,two_U,two_o,⟨True.intro,two_o,True.intro⟩,⟨True.intro,True.intro⟩,True.intro⟩

theorem bare_watch (n) : Bare (watchTm (Γ := Γ) n) := by
  refine ⟨two_C,two_C,two_U,two_o,bare_word ?_ ?_ n⟩
  · exact ⟨True.intro,two_o,True.intro⟩
  · exact ⟨⟨True.intro,two_o,⟨True.intro,True.intro⟩,True.intro⟩,True.intro⟩

theorem bare_pass {v u : Tm Γ C} (p : Bare v) (q : Bare u) : Bare (passTm v u) :=
  ⟨⟨bare_watch 1,p⟩,q⟩

theorem bare_marks {x : Inputs d Γ} {v : Tm Γ C} (p : ∀ i, Bare (x i)) (q : Bare v) :
    Bare (marksTm x v) := by
  induction d with
  | zero => exact q
  | succ _ ih => exact ⟨⟨bare_watch 3,p 0⟩,ih (x := fun i => x i.succ) (fun i => p _)⟩

theorem bare_supply {t : StateTm d Γ} {x : Inputs d Γ} (p : Bare t) (q : ∀ i, Bare (x i)) :
    Bare (supply t x) := by
  induction d with
  | zero => exact p
  | succ _ ih => exact ih (t := .app t (x 0)) (x := fun i => x i.succ) ⟨p,q 0⟩ (fun i => q _)

theorem bare_pack (f : Body d Γ)
    (p : ∀ {Δ : Ctx} (ρ : Ren Γ Δ) (x : Inputs d Δ), (∀ i, Bare (x i)) → Bare (f ρ x)) :
    Bare (pack f) := by
  induction d generalizing Γ with
  | zero => exact p _ _ (fun i => Fin.elim0 i)
  | succ k ih =>
    rw [pack]
    refine ⟨two_C,ih _ ?_⟩
    intro Δ ρ x q
    apply p
    intro i
    cases i using Fin.cases with
    | zero => exact True.intro
    | succ j => exact q j

theorem bare_guard {t : StateTm d Γ} (p : Bare t) : Bare (guardTm t) :=
  bare_pack _ (fun ρ _ q => bare_marks q ⟨bare_clean,bare_supply (bare_ren p ρ) q⟩)

theorem bare_token (w : Mode (Fin d)) (i) : Bare (tokenTm (Γ := Γ) w i) := by
  apply bare_guard
  apply bare_pack
  intro Δ ρ x q
  induction List.finRange d with
  | nil => exact bare_numeral 1
  | cons j _ ih =>
    apply bare_join _ ih
    unfold select
    split
    · exact q _
    · exact bare_numeral 1

end Matching.Adversary.Arena.Code
