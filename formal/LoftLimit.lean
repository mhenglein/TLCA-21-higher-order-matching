import LoftPair

namespace Matching.Loft

open Matching.Examples (A)

namespace Limit

abbrev D := A ⇒ A
abbrev J := D ⇒ A
abbrev S := J ⇒ A
abbrev K := S ⇒ A
abbrev Y := K ⇒ A

def s : Slots 0 K 1 := .op J (.stop 0)

/-- λw. w (λf. f (λx. x)) -/
def y : Tm [] Y :=
  .lam (.app (.var .vz) (.lam (.app (.var .vz) (.lam (.var .vz)))))

/-- λa. a (λg. g c) -/
def w : Tm [] K :=
  .lam (.app (.var .vz) (.lam (.app (.var .vz) (.con 1))))

theorem failed :
    (Y ⇒ A).order = 7 ∧ gate K = false ∧ Shade 0 Y y ∧ ¬ Shade 0 K w ∧
    Conv (.app y w) (.con 1) ∧ Conv (.app (proxy 0 s y) w) (.con 0) ∧
    Conv (.app (drop 0 [] s) w) (.con 0) ∧ ¬ Conv w (round 0 s w) := by
  have h : Shade 0 Y y := (erase_facts y 0).1
  have v : Conv (.app y w) (.con 1) := conv_iff.mpr rfl
  have r : Conv (.app y (round 0 s w)) (.con 0) := conv_iff.mpr rfl
  have q : Clear 0 (.con 1 : Tm [] A) := by
    intro a
    rw [Exposure.fixed (.base (.con _)),symbols]
    simp
  refine ⟨rfl,rfl,h,fun z => h.app z (q.conv v.symm),v,
    (proxy_app s y w).trans r,conv_iff.mpr rfl,?_⟩
  intro e
  exact shaded 0 [] A (q.conv (v.symm.trans (((Conv.refl y).app e).trans r)))

end Limit

end Matching.Loft
