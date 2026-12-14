import VisitRestart
import TraceCutDecision

namespace Matching.Visit

open TraceCut (params Trial Fits Ordered)
open StretchOps (maximum Succeeds count Suite)
open Matching.Callback (Matches)
open Ground (expense)

/-- The only requested certificate concerns a *minimum*
for the ordered list. There is no claim about other fillings. -/
def Restarts (P : Problem) (a : Ty) (d : Nat) :=
  ∀ t : Tm (params a []) (.atom a.result), Long t → Uses P.alphabet t →
    ∀ ps : List (Trial (params a [])), ps.length ≤ (Positive.keys (frame P.rhs) a).rows.length →
      (∀ p ∈ ps, Succeeds (frame P.rhs) t p) → Ordered a.result ps →
      ∃ u, Long u ∧ Uses P.alphabet u ∧ Matches ps t u ∧ Minimum P.alphabet ps u ∧
        Route (maximum P) sameΓ u d (maximum P)

def allowance (P : Problem) (d : Nat) (a : Ty) :=
  max (TraceCut.minimum a) (bound (frame P.rhs) (maximum P) (d+1) (count (params a [])))

def budget (P : Problem) (d : Nat) := peak (P.unknowns.map (allowance P d))

variable {Γ : Ctx} {P : Problem} {a : Ty} {d n : Nat}

theorem narrow (t : Tm Γ a) (h : count Γ + expense t ≤ n) : Live.narrow n t = true := by
  have e : count Γ ≤ n := by omega
  induction t with
  | var => exact Cellular.within _ e
  | con => rfl
  | app _ _ l r =>
    rw [expense] at h
    exact Matching.Callback.fit_app e (l (by omega) e) (r (by omega) e)
  | lam t ih =>
    rw [expense] at h
    exact (Bool.and_eq_true _ _).mpr ⟨Cellular.within _ e,
      ih (by rw [StretchOps.step_count]; omega) (by rw [StretchOps.step_count]; omega)⟩

theorem cover (p : Restarts P a d) (m : a ∈ P.unknowns)
    {t : Tm (params a []) (.atom a.result)} (l : Long t) (g : Uses P.alphabet t)
    (ps : List (Trial (params a []))) (n : ps.length ≤ (Positive.keys (frame P.rhs) a).rows.length)
    (s : ∀ z ∈ ps, Succeeds (frame P.rhs) t z) (k : Ordered a.result ps) :
    ∃ u, Fits (budget P d) u ∧ Matches ps u t := by
  obtain ⟨u,f,r,v,h,y⟩ := p t l g ps n s k
  have w : ∀ z ∈ ps, Succeeds (frame P.rhs) u z := by
    intro z a
    have e := (v z a).semantic (frame P.rhs).interp (frame P.rhs).env
    unfold Succeeds Frame.observe Frame.denote
    rw [← e]
    exact s z a
  have c : a ∈ P.palette := List.mem_flatMap.mpr ⟨a,List.mem_append_left _ m,a.mem_pieces⟩
  have b := StretchOps.parameter (Γ := []) c (by intro _ x; cases x)
  have j := width_at y ⟨StretchOps.alphabet P,fun _ i => (StretchOps.extras (b i)).1,
    StretchOps.atomic P _,f,r,h.best w⟩
  have q : allowance P d a ≤ budget P d := le_peak (List.mem_map.mpr ⟨a,m,rfl⟩)
  exact ⟨u,⟨f,narrow _ (Nat.le_trans j (Nat.max_le.mp q).2)⟩,fun z j => (v z j).symm⟩

end Matching.Visit
