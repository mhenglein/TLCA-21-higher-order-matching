import ScanVisitApply

namespace Matching.Scan.Visit

open TraceCut (Trial params wrap supply trial Fits Sample Ordered Marked visits Tape Word
  quiet mute silent)
open Positive (Args Probe fill)
open TypedSpines (arrows)
open HOM (Inputs Query)
variable {L : Type} {ts : List GT} {Γ Δ : Ctx} {a b : Ty} {n : Nat}

/-- Closing the prefix of parameters cannot increase the maximum
number of live function variables anywhere in the body. -/
theorem close (a : Ty) (Γ : Ctx) (t : Tm (params a Γ) (.atom a.result)) (h : Fits n t) :
    Fits n (wrap Γ a t) := by
  induction a generalizing Γ with
  | atom => exact h
  | arr a b _ ih =>
    let u := wrap (a :: Γ) b t
    have k : Fits n u := ih _ t h
    have r : Live.width (.lam u) ≤ Live.width u := by
      apply (Live.unique _).length_le_of_subset
      intro i m
      exact Live.mem.mpr (List.mem_filter.mp (Live.mem.mp m)).1
    exact ⟨.lam k.1,(Bool.and_eq_true _ _).mpr
      ⟨decide_eq_true (Nat.le_trans r (Live.root k.2)),k.2⟩⟩

theorem strip (a : Ty) (Γ : Ctx) (t : Tm (params a Γ) (.atom a.result))
    (h : Fits n (wrap Γ a t)) : Fits n t := by
  induction a generalizing Γ with
  | atom => exact h
  | arr a b _ ih =>
    apply ih (a :: Γ)
    exact ⟨by cases h.1; assumption, ((Bool.and_eq_true _ _).mp h.2).2⟩

def AtWidth (m : HOM.Matching) (n : Nat) :=
  ∃ t : Body (kind m.parameters), Fits n t ∧ SolvesRows m t

theorem rebuild {a : Ty} (σ : Sub [a] []) {t : Tm [] a} (e : t = σ .vz) :
    @push [] [] a t empty = @σ := by
  funext _ i
  cases i with
  | vz => exact e
  | vs j => cases j

theorem same (m : HOM.Matching) (n : Nat) :
    AtWidth m n ↔ Live.ExistsWidth (compile m) n := by
  constructor
  · rintro ⟨t,h,y⟩
    refine ⟨_,(joint _ _).mp y,?_⟩
    intro _ x
    change Var [kind m.parameters] _ at x
    cases x with
    | vz => exact close _ _ _ h
    | vs i => cases i
  · rintro ⟨s,h,k⟩
    let a := kind m.parameters
    let x : Var [a] a := .vz
    obtain ⟨t,l,e⟩ := TraceCut.opened (s x) (k x).1
    have eq := rebuild s e
    refine ⟨t,strip _ _ _ (e.symm ▸ (show Fits n (s x) from k x)),(joint _ _).mpr ?_⟩
    rw [eq]
    exact h

theorem has_body (m : HOM.Matching) (s : Solvable (compile m)) :
    ∃ t : Body (kind m.parameters), Long t ∧ SolvesRows m t := by
  obtain ⟨_,e⟩ := (eventually _).mp s
  obtain ⟨σ,h,k⟩ := search_iff.mp e
  let a := kind m.parameters
  let x : Var [a] a := .vz
  obtain ⟨t,l,w⟩ := TraceCut.opened (σ x) (k x).1
  have eq := rebuild σ w
  exact ⟨t,l,(joint _ _).mpr (eq.symm ▸ h)⟩

end Matching.Scan.Visit
