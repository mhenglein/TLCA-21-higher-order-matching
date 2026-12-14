import AdvBareBox

/-! Every recipe used to implement a command constructs bare syntax.
The same holds as the callback binds successively more answers. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}

variable {s t : StateTm d Γ} {u : RepliesTm d Γ}

theorem bare_recipe (hs : Bare s) (ht : Bare t) (hu : ∀ i, Bare (u i))
    {x : Tm Γ C} (hx : Bare x) (r : Recipe (Fin d)) :
    Bare (use (syntaxOps s t u) x r) := by
  induction r with
  | seed => exact hx
  | unit => exact bare_numeral 1
  | double => exact bare_numeral 2
  | mul _ _ f g => exact bare_join f g
  | left _ f => exact bare_supply hs f
  | right _ f => exact bare_supply ht f
  | child i _ h => exact ⟨hu i,h⟩

theorem bare_body (hs : Bare s) (ht : Bare t) (hu : ∀ i, Bare (u i))
    (r : Recipe (Fin d)) : Bare (bodyTm s t u r) := by
  refine ⟨two_C,bare_recipe (bare_ren hs shift) (bare_ren ht shift)
    (u := fun i => ren shift (u i)) (fun i => bare_ren (hu i) shift) ?_ r⟩
  exact True.intro

theorem bare_keep {z : Tm Γ C} {v : Tm Γ A} (hz : Bare z) (hv : Bare v) :
    Bare (keepTm z v) := by
  refine ⟨two_C,bare_pass (bare_ren hz shift) ?_⟩
  exact ⟨bare_ren hv shift,True.intro⟩

theorem bare_sample (hs : Bare s) : Bare (sampleTm s) :=
  bare_supply hs (x := fun _ => numeral 1) (fun _ => bare_numeral 1)

theorem bare_done (hs : Bare s) (B : Board (Fin d)) (w : Mode (Fin d)) :
    Bare (doneTm B w s) := by
  apply bare_guard (d := 1)
  apply bare_keep (bare_sample hs)
  apply bare_body hs hs
  exact fun _ => ⟨two_C,True.intro⟩

theorem bare_joinTm (hs : Bare s) (ht : Bare t) (hu : ∀ i, Bare (u i))
    (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (a : Act) :
    Bare (joinTm B P w a s t u) := by
  apply bare_guard (d := 1)
  apply bare_keep (bare_sample hs)
  apply bare_keep (bare_sample ht)
  refine bare_keep ?_ (bare_body hs ht hu _)
  exact ⟨hu _,bare_numeral 1⟩

theorem bare_save (hu : ∀ i, Bare (u i)) (i j) : Bare (save u i j) := by
  unfold save put
  split
  · exact True.intro
  · exact bare_ren (hu _) shift

theorem bare_walk {h : Tm Γ (Child (Box d))} {k : Tm Γ Obs}
    (hs : Bare s) (ht : Bare t) (hh : Bare h) (hk : Bare k) (hu : ∀ i, Bare (u i))
    (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (a : Act) (l) :
    Bare (walkTm B P w a s t h k l u) := by
  induction l generalizing Γ with
  | nil => exact ⟨hk,bare_joinTm hs ht hu B P w a⟩
  | cons i _ ih =>
    exact ⟨⟨⟨hh,bare_token w i.1⟩,bare_token w i.2⟩,two_A,
      ih (bare_ren hs shift) (bare_ren ht shift) (bare_ren hh shift)
        (bare_ren hk shift) (bare_save hu i)⟩

theorem bare_action (B : Board (Fin d)) (P : Palette (Fin d)) (w : Mode (Fin d)) (g a) :
    Bare (actionTm (Γ := Γ) B P w g a) := by
  unfold actionTm
  refine ⟨two_box _,two_box _,two_child _,two_obs,?_⟩
  apply bare_walk <;> first | exact True.intro | exact fun _ => ⟨two_C,True.intro⟩

theorem bare_halt (B : Board (Fin d)) (w : Mode (Fin d)) :
    Bare (haltTm (Γ := Γ) B w) := by
  refine ⟨two_box _,two_obs,True.intro,?_⟩
  apply bare_done
  exact True.intro

end Matching.Adversary.Arena.Code
