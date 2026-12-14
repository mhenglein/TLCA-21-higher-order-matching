import StretchMinimum

namespace Matching.StretchOps

open Callback
open TraceCut (Trial)
open CompleteHead (Rates)
open Ground (expense)

/-- All the tests use the same program for each marked slot.
The gate equations and the safety condition concern different
interpretations of that same trial. -/
structure Scheme (F : Frame) (M : Nat) (A : Sig) (Γ : Ctx) where
  labels : Labels Γ
  plan : Plan Γ
  rates : Rates Γ
  types : Context F M Γ
  fees : Funded labels rates rates
  prepared : Prepared A plan
  price : Priced plan rates rates

def limit (F : Frame) (M N z : Nat) := walk F M (N * weight F) (grow F M z)

variable {Γ : Ctx} {i M N z : Nat} {F : Frame} {A : Sig} {ps : List (Trial Γ)} {t : Tm Γ (O i)}

/-- A simultaneous width estimate with no bound on reentry, number
of ground variables in Γ or trial syntax size. A successful
read requires an external context shorter than the frame limit. -/
theorem shorten (s : Alphabet F M A) (a : Scale F M (O i))
    (g : Uses A t) (l : Long t) (p : Scheme F M A Γ)
    (h : Valid F p.labels p.plan ps t) (tests : ps.length ≤ N) (base : count Γ ≤ z) :
    ∃ u, Long u ∧ Uses A u ∧ Matches ps t u ∧
      count Γ + expense u ≤ limit F M N z := by
  obtain ⟨u,b,v,q,m⟩ := minimize p.fees g l ps
  have w := h.transfer q
  have st := m.stable w p.fees
  have height := m.depth w p.price p.prepared b v
  exact ⟨_,b,v,q,segments s p.types (q := true) b v a st
    (st.next s p.types v b a base) (Nat.le_trans height (Nat.mul_le_mul_right _ tests))⟩

end Matching.StretchOps
