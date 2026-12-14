import CallbackBudget

namespace Matching.Callback

open Ground (higher)
open TraceCut (params Fits)
open Positive (keys Probe PositiveSuite Passes)

def Accepted (a : Ty) := ∀ b ∈ params a [], Kind b

def Applies (P : Problem) := ∀ a ∈ P.unknowns, Accepted a

def allowance (P : Problem) (a : Ty) :=
  let F := frame P.rhs
  (higher (params a [])).length + 1 +
    (keys F a).rows.length * peak (F.pool.map costOf) * cap P

def budget (P : Problem) := peak (P.unknowns.map (allowance P))

variable {Γ : Ctx} {a : Ty} {P : Problem}

theorem parameters (m : a ∈ P.palette) (h : InRange (cap P) Γ) :
    InRange (cap P) (params a Γ) := by
  induction a generalizing Γ with
  | atom => exact h
  | arr a b _ ih =>
    obtain ⟨p,q⟩ := palette_closed m
    exact ih q (range_cons h (piece_limited p))

theorem wrap_uses {A : Sig} (a : Ty) (Γ : Ctx) (t : Tm (params a Γ) (O a.result))
    (u : Uses A (TraceCut.wrap Γ a t)) : Uses A t := by
  induction a generalizing Γ with
  | atom => exact u
  | arr _ _ _ ih => exact ih _ _ u

theorem enough {t : Tm (params a []) (O a.result)} {ps : List (Probe a)}
    (s : PositiveSuite (frame P.rhs) (TraceCut.wrap [] a t) ps) :
    need (ps.map TraceCut.trial) t (cap P) ≤ allowance P a := by
  have w := bill_le (t := t) (ps := ps.map TraceCut.trial) (F := frame P.rhs) (by
    intro q e
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp e
    exact (TraceCut.tested p t).same_nf ▸ (s.2 _ h).2)
  rw [List.length_map] at w
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.le_trans w (Nat.mul_le_mul_right _ s.1))) _

theorem fits_body (m : a ∈ P.unknowns) (k : Accepted a) {t : Tm [] a} (l : Long t)
    (u : Uses P.alphabet t) {ps : List (Probe a)} (s : PositiveSuite (frame P.rhs) t ps) :
    ∃ w, Fits (budget P) w ∧ Passes t w ps := by
  obtain ⟨v,o,rfl⟩ := TraceCut.opened t l
  have f : a ∈ P.palette := List.mem_flatMap.mpr ⟨a,List.mem_append_left _ m,a.mem_pieces⟩
  have q : need (ps.map TraceCut.trial) v (cap P) ≤ budget P :=
    Nat.le_trans (enough s) (le_peak (List.mem_map.mpr ⟨a,m,rfl⟩))
  have g := parameters (Γ := []) f (by intro _ h; cases h)
  obtain ⟨w,e,p⟩ := compress (symbol_limited P) g k v o (wrap_uses _ _ _ u) _ q
  have b : (higher (params a [])).length ≤ budget P := by unfold need at q; omega
  refine ⟨_,TraceCut.wrapped a [] w b e,?_⟩
  intro j x
  exact (TraceCut.tested j v).trans ((p _ (List.mem_map_of_mem x)).trans
    (TraceCut.tested j w).symm)

theorem one (m : a ∈ P.unknowns) (k : Accepted a)
    {t : Tm [] a} (h : Long t) (u : Uses P.alphabet t) :
    ∃ w : Tm [] a, Fits (budget P) w ∧ Positive.Preserves (frame P.rhs) a []
      ((frame P.rhs).denote t) ((frame P.rhs).denote w) := by
  obtain ⟨ps,p,z⟩ := Positive.finite_tests (frame P.rhs) t
  obtain ⟨w,q,d⟩ := fits_body m k h u p
  exact ⟨_,q,z w d⟩

end Matching.Callback
