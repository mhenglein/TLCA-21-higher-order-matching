import LoftPath

namespace Matching.Loft

open Exposure (normal correct)
open SelectorUse (hold)

variable {Γ Δ Ξ Ω : Ctx} {a b c : Ty} {d i k : Nat}

/-- The normal form contains no marker of serial d at any type. -/
def Clear (d : Nat) (u : Tm Γ a) := ∀ a, (a,d) ∉ symbols (normal u)

variable {t u : Tm Γ a}

theorem Clear.conv (p : Clear d t) (q : Conv t u) : Clear d u := by
  unfold Clear at *
  rwa [← Exposure.same q]

theorem Clear.ren (ρ : Ren Γ Δ) : Clear d (ren ρ t) ↔ Clear d t := by
  unfold Clear
  rw [Exposure.normal_ren,(Exposure.rename _ _).2.1]

theorem Clear.lam {t : Tm (a :: Γ) b} : Clear d (.lam t) ↔ Clear d t := by
  unfold Clear
  rw [Exposure.normal_lam,symbols]

theorem no_marker (t : Tm Γ a) : ∃ d, Clear d t := by
  let K := symbols (normal t)
  refine ⟨peak (K.map Prod.snd)+1,?_⟩
  intro b p
  have h : peak (K.map Prod.snd)+1 ≤ peak (K.map Prod.snd) :=
    le_peak (List.mem_map.mpr ⟨_,p,rfl⟩)
  exact Nat.not_succ_le_self _ h

end Matching.Loft
