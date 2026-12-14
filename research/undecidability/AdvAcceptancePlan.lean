import AdvAcceptance

/-! Both directions of the semantic reduction. The reverse direction
takes exactly the control classification as its remaining premise. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

theorem win_accepted (p : Plan 1)
    (h : ∀ b, plays (B.game b) p (start B b)) :
    Accepted B P (witness (Box d) p) := by
  have q : Pass B (request B) (wire B P p) := by
    apply play_pass
    intro i x k
    unfold request at k
    subst x
    exact h i
  have r := (read_pass (P := P) (interpret_acts B P p)).mpr q
  intro j k
  rw [run_witness]
  exact r j k

theorem accept_win (control : Extracts (language B) (engine B P) z) (h : Accepted B P z) :
    common B := by
  rcases control with bad|⟨u,p,q⟩
  · have e := h ⟨kill B,two,one⟩ (List.mem_cons_self)
    rw [bad] at e
    cases e
  · have a : ∀ j ∈ trials B P, readAt j.input (u j.row) = some j.goal.num :=
      fun j k => (q j.row _).symm.trans (h j k)
    obtain ⟨w,g,r⟩ := nonzero p (a ⟨kill B,two,one⟩ List.mem_cons_self)
    exact (winning_iff B).mp (g.force _ ((read_pass r).mp a))

end Matching.Adversary.Arena.Code
