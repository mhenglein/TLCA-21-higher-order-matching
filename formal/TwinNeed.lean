import TwinLocate

namespace Matching.Twin.GroundProbe

open Examples
open Counting (D R)
open Choice (Duo Want)

variable {t : Tm [] Want}

def Needed (t : Tm [] Want) := ∃ v : Tm Columns A, t = .lam (.lam (.lam v)) ∧ Capture v

theorem need (l : Long t) (h : Exact t) : Needed t := by
  cases l with
  | lam u =>
    cases u with
    | lam v =>
      cases v with
      | lam w =>
        rename_i x
        refine ⟨_,rfl,?_⟩
        rcases (locate x initial).1 w (Nat.le_add_right 1 2) with p|p
        · have r : Block 0 (read true x) (read false x) := p
          exact False.elim (r.2 h.1 h.2)
        · exact p

theorem pair (l : Long t)
    (h : Conv (Choice.call t Choice.leftDuo Choice.kTerm) Choice.outer)
    (v : Conv (Choice.call t Choice.rightDuo Choice.kAgain) Choice.inner) : Needed t :=
  need l (forced h v)

theorem every {ts : Script} (h : ∀ s : Test, Conv (sub s.give (filled ts)) main)
    (p : t ∈ ts) (l : Long t) : Needed t :=
  need l (all_exact (fun s => trial_forces (h s)) _ p)

theorem long_form (h : Exact t) : ∃ u, Long u ∧ Conv t u ∧ Needed u := by
  obtain ⟨u,e,k,_⟩ := normal_exists t
  have z (s : Bool) : report t s = report u s := by
    unfold report
    rw [e.semantic muted dark]
  exact ⟨_,k,e,need k ⟨(z true).symm.trans h.1,(z false).symm.trans h.2⟩⟩

end Matching.Twin.GroundProbe
