import TwinPost

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

def external : Assignment Marks Choice.Rigids :=
  extend (a := A) (D := Marks) goal
    (extend (a := D) (D := Marks) pushR (extend (a := D) (D := Marks) pushL dark))

theorem relabel (t : Tm [] Want) : eval muted external (ren Choice.up t) = eval muted dark t := by
  rw [eval_ren]
  congr 1
  funext _ j
  cases j

theorem forced {t : Tm [] Want}
    (h : Conv (Choice.call t Choice.leftDuo Choice.kTerm) Choice.outer)
    (v : Conv (Choice.call t Choice.rightDuo Choice.kAgain) Choice.inner) :
    Exact t := by
  have e := h.semantic muted external
  have f := v.semantic muted external
  simp only [Choice.call,eval,relabel] at e f
  exact ⟨e,f⟩

theorem separation :
    (∃ t, Conv (Choice.call t Choice.leftDuo Choice.kTerm) Choice.outer ∧
          Conv (Choice.call t Choice.rightDuo Choice.kAgain) Choice.inner) ∧
    ¬ ∃ t, Conv (Choice.call t Choice.leftDuo Choice.kTerm) Choice.outer ∧
          Conv (Choice.call t Choice.rightDuo Choice.kAgain) Choice.inner ∧ Through t :=
  ⟨⟨Choice.useBoth,Choice.works⟩,fun ⟨_,h,v,r⟩ => cannot (forced h v) r⟩

end Matching.Twin.GroundProbe
