import CallbackFold

namespace Matching.Callback

open TraceCut (Trial)
open CompleteHead (Rates charge)
open Ground (expense)

variable {Γ : Ctx} {i M : Nat} {B : Labels Γ} {A : Sig}
  {ps : List (Trial Γ)} {t : Tm Γ (O i)} {r : Rates Γ}

def fee (r : Rates Γ) (t : Tm Γ (O i)) : Nat := charge r t

/-- Auxiliary gates are variables here. Every marked parameter
must have its own valid panel on every trial in the list. -/
theorem minimum (f : Funded B r r) (s : Symbols M A) (c : InRange M Γ)
    (h : ∀ p ∈ ps, Input B 0 (onTrial p)) (v : Uses A t) (l : Long t) :
    ∃ u, Long u ∧ Uses A u ∧ Matches ps t u ∧ expense u ≤ bill ps t * M := by
  let ok (u : Tm Γ (O i)) := Long u ∧ Uses A u ∧ Matches ps t u
  obtain ⟨u,⟨lo,g,q⟩,best⟩ := CompleteHead.least (fee r) (ok := ok)
    ⟨t,l,v,fun _ _ => .refl _⟩
  obtain ⟨n,X,ed,cost,paid⟩ := edits s u B c g lo
  obtain ⟨L,y,b⟩ := charge_list (ps := ps) ed.start (fun p m => paid _ _ (h _ m))
  have cover : List.range n ⊆ L := by
    intro j m
    apply Classical.byContradiction
    intro e
    obtain ⟨w,a,z,d,o⟩ := improved f ed j (List.mem_range.mp m)
    have better : ok w :=
      ⟨a,z,fun p k => (q _ k).trans ((b _ e p k).trans (d.subst p.give))⟩
    exact Nat.not_lt_of_le (best w better) o
  have z := List.nodup_range.length_le_of_subset cover
  rw [List.length_range] at z
  rw [q.price]
  exact ⟨u,lo,g,q,Nat.le_trans cost (Nat.mul_le_mul_right _ (Nat.le_trans z y))⟩

theorem bill_le {F : Frame} (h : ∀ p ∈ ps, nf (sub p.give t) ∈ F.pool) :
    bill ps t ≤ ps.length * peak (F.pool.map costOf) := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have q : costOf (nf (sub p.give t)) ≤ peak (F.pool.map costOf) :=
      le_peak (List.mem_map.mpr ⟨_,h _ List.mem_cons_self,rfl⟩)
    have e := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    rw [bill,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add e q

end Matching.Callback
