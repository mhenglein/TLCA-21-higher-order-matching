import SideWhole
import CallReplies
import InterpolationBound

namespace Matching.Side

open Ground (expense)
open Positive (Probe ask SuiteBound)
open TraceCut (trial tested)

/-- A test may finish at the very last permitted level with a
subtree which still has binders. Leave room for those binders. -/
def expanded (P : Problem) : Frame :=
  ⟨(frame P.rhs).pool,(frame P.rhs).limit + (nf P.rhs).binders⟩

variable {P : Problem} {a : Ty} {p : Probe a} {t : Tm [] a}

theorem readable (v : p.ctx.length < (frame P.rhs).limit) (m : nf (ask p t) ∈ (frame P.rhs).pool) :
    (expanded P).observe (ask p t) = some (nf (ask p t)) := by
  obtain ⟨r,s⟩ := CallDemand.subparts (t := nf P.rhs) m
  exact ((expanded P).accurate_nf _).2 ⟨r,Nat.add_lt_add_of_lt_of_le v s⟩

/-- One replacement for *all* probes passing the two tests
from PositiveSuite, with no bound on the number of probes. -/
theorem every (h : guard P = true) (m : a ∈ P.unknowns) (l : Long t) (g : Uses P.alphabet t) :
    ∃ u, Long u ∧ Uses P.alphabet u ∧ expense u ≤ ceiling P (expanded P) ∧
      ∀ p : Probe a, p.ctx.length < (frame P.rhs).limit → nf (ask p t) ∈ (frame P.rhs).pool →
        Conv (ask p t) (ask p u) := by
  obtain ⟨v,j,rfl⟩ := TraceCut.opened t l
  obtain ⟨u,r,b,k,w⟩ := closed_body (F := expanded P) h m j (Matching.Callback.wrap_uses _ _ _ g)
  obtain ⟨e,z,_,q⟩ := close (P := P) (Γ := []) (a := a) r b k
  rw [← q] at w
  refine ⟨_,e,z,Nat.le_trans (Nat.le_add_left _ _) w,?_⟩
  intro p d c
  have s : StretchOps.Succeeds (expanded P) v (trial p) := by
    have y := readable d c
    have eq := (tested p v).semantic (expanded P).interp (expanded P).env
    unfold StretchOps.Succeeds
    unfold Frame.observe Frame.denote at y ⊢
    rw [eq] at y
    exact ⟨_,y⟩
  exact (tested p v).trans ((k.test (Visit.regular _) s).trans (tested p u).symm)

theorem suite (h : guard P = true) (m : a ∈ P.unknowns) :
    SuiteBound P a (ceiling P (expanded P)) := by
  intro t l g ps v
  obtain ⟨u,e,z,y,k⟩ := every h m l g
  exact ⟨u,e,z,y,fun p j => k p (v.2 _ j).1 (v.2 _ j).2⟩

theorem affordable (h : guard P = true) : Solvable P → Ground.Affordable P (ceiling P (expanded P)) :=
  Positive.via_suites (fun _ => suite h)

end Matching.Side
