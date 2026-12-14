import TraceCutCell

/-! A larger context can read any old variable any number of
times. At the extra assignment each reading can independently
take its value from a different trial. Constant inputs can also
be supplied at any type. -/
namespace Matching.TraceCut

open Cellular (Env Signal Gen run ready)

variable {Γ Δ : Ctx} {i : Nat} {ps : List (Trial Γ)}

def Mixed (ps : List (Trial Γ)) (d : Trial Γ → Env Δ) (e : Env Δ) :=
  ∀ {b} (j : Var Δ b), (∀ p ∈ ps, d p j = e j) ∨
    ∃ (x : Var Γ b) (r : Trial Γ), r ∈ ps ∧ e j = r.light x ∧
      ∀ p ∈ ps, d p j = p.light x

def Closed (i : Nat) (ps : List (Trial Γ)) :=
  ∀ {Δ} (t : Tm Δ (.atom i)) (d : Trial Γ → Env Δ) (e : Env Δ), Mixed ps d e →
    (∀ p ∈ ps, run t (d p) = true) → run t e = true

theorem generated {s : Signal Δ} (u : Single i ps) (v : ps ≠ [])
    (d : Trial Γ → Env Δ) (e : Env Δ) (h : Mixed ps d e)
    (g : Gen i Δ s) (w : ∀ p ∈ ps, s (d p) = true) : s e = true := by
  obtain ⟨p,l⟩ := List.exists_mem_of_ne_nil _ v
  induction g with
  | dark => exact w p l
  | @node I _ a j k y t _ ih =>
    dsimp only at w ⊢
    rcases h j with f | ⟨x,r,m,z,o⟩
    · rcases Cellular.chooses y (e j) with ⟨b,c⟩ | ⟨q,c⟩
      · have a := w p l
        rw [f _ l,c] at a
        exact (c _).trans a
      · rw [c]
        refine ih q ?_
        intro a m
        have b := w a m
        rw [f _ m,c] at b
        exact b
    · have good (a) (b : a ∈ ps) :
          Cellular.ask k (a.light x) (fun j => t j (d a)) = true := by
        rw [← o a b]
        exact w a b
      obtain ⟨q,c⟩ := at_cell u x y good m
      dsimp only at z
      rw [z,c r m]
      exact ih q fun a b => (c a b _).symm.trans (good a b)

theorem mixed (u : Single i ps) (v : ps ≠ []) : Closed i ps := by
  intro Δ t d e h w
  let r := Exposure.normal t
  have g := (ready (i := i) r).1 (Exposure.correct t).2
  have eq (z : Env Δ) : run t z = run r z := (Exposure.correct t).1.semantic _ _
  rw [eq]
  exact generated u v d e h (g rfl) fun p l => (eq _).symm.trans (w p l)

end Matching.TraceCut
