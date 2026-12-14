import TwinNeed

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

/-- The first argument passes its own bound variable to a new
unary operation. The second one uses only a ground sample. -/
abbrev Local := D :: Columns

def forward : Tm Local D := .lam (.app (.var (.vs .vz)) (.var .vz))

def sample : Tm Local A := .app (.var .vz) (.con 0)
def constant : Tm Local D := .lam (ren shift sample)

def rebuilt : Tm [] Want :=
  .lam (.lam (.lam (.app (.app (.var (.vs (.vs .vz)))
    (.lam (.app (.var (.vs (.vs .vz))) forward)))
    (.lam (.app (.var (.vs .vz)) constant)))))

theorem opposite : ¬ Factors forward ∧ Factors constant := by
  constructor
  · intro p
    have h : Pair D pushR (fun _ => other) := by
      intro x y w
      exact ⟨fun l => w.1 (lane_head l),fun e => nomatch e⟩
    have k := p.stable (initial.enter (by decide) h)
    exact (sampled k).2 rfl rfl
  · refine ⟨[A],.lam (.var (.vs .vz)),push sample (empty (Δ := Local)),?_,.refl _⟩
    intro _ j
    cases j with
    | vz => exact .inl ⟨_,rfl⟩
    | vs i => cases i

theorem possible : Long rebuilt ∧ Needed rebuilt ∧
    Conv (Choice.call rebuilt Choice.leftDuo Choice.kTerm) Choice.outer ∧
    Conv (Choice.call rebuilt Choice.rightDuo Choice.kAgain) Choice.inner := by
  have f : Long forward := .lam (.base (.app (.var _) (.base (.var _))))
  have c : Long constant := .lam (.base (.app (.var _) (.base (.con _))))
  have l : Long rebuilt :=
    .lam (.lam (.lam (.base (.app (.app (.var _) (.lam (.base (.app (.var _) f))))
      (.lam (.base (.app (.var _) c)))))))
  exact ⟨l,need l ⟨rfl,rfl⟩,conv_iff.mpr rfl,conv_iff.mpr rfl⟩

end Matching.Twin.GroundProbe
