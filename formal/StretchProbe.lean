import StretchCompress

namespace Matching.StretchOps

open Callback
open Positive (Probe keys Captures Passes Preserves observed Key)
open TraceCut (params wrap trial tested)

variable {a : Ty} {F : Frame} {ps : List (Probe a)}

def Suite (F : Frame) (t : Tm [] a) (ps : List (Probe a)) :=
  ps.length ≤ (keys F a).rows.length ∧ ∀ p ∈ ps, ∃ c, F.observe (Positive.ask p t) = some c

/-- Retain the successful observation in the finite sampling lemma. -/
theorem tests (F : Frame) (t : Tm [] a) :
    ∃ ps : List (Probe a), Suite F t ps ∧
      ∀ u : Tm [] a, Passes t u ps → Preserves F a [] (F.denote t) (F.denote u) := by
  obtain ⟨ps,d,g,w⟩ := Positive.sample (keys F a).rows (Captures F t)
  refine ⟨ps,⟨d,fun p m => (g p m).choose_spec.2.2⟩,?_⟩
  intro u pass
  apply Positive.promote
  intro Δ ρ hr s c h
  have l : Δ.length < F.limit := by
    rw [Frame.read] at h
    split at h
    · assumption
    · cases h
  let k : Key F a := (Positive.run F s,⟨Δ.length,l⟩)
  have m : Captures F t k ⟨Δ,s⟩ :=
    ⟨rfl,rfl,c,(observed F _ _).trans h⟩
  obtain ⟨p,i,z,e,_⟩ := w k ((keys F a).covers k) ⟨_,m⟩
  have same : F.denote (Positive.ask p t) = F.denote (Positive.ask p u) :=
    (pass _ i).semantic _ _
  have eq : F.observe (Positive.ask p t) = F.observe (Positive.ask p u) :=
    congrArg (fun x => F.read x p.ctx.length) same
  rw [observed,observed,z,e] at eq
  exact eq.symm.trans h

theorem Suite.trials {t : Tm (params a []) (O a.result)} (h : Suite F (wrap [] a t) ps) :
    ∀ p ∈ ps.map trial, Succeeds F t p := by
  intro p m
  obtain ⟨q,d,rfl⟩ := List.mem_map.mp m
  obtain ⟨c,e⟩ := h.2 q d
  have eq : F.denote (Positive.ask q (wrap [] a t)) = F.denote (sub (trial q).give t) :=
    (tested q t).semantic _ _
  refine ⟨c,?_⟩
  unfold Frame.observe at e ⊢
  rw [eq] at e
  exact e

end Matching.StretchOps
