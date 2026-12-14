import VisitBest

namespace Matching.Visit

open TraceCut (Trial)
open Matching.Callback (Matches Labels onTrial)
open StretchOps (Keep Succeeds Inputs)
open Saturation (Form)

open Visibility (heads)
open StretchOps (abstractGround key ground_keep restore smaller_formal)

def H (F : Frame) := peak (F.pool.map heads)
def casesAt (F : Frame) (Γ : Ctx) := (F.environments (Ground.higher Γ)).rows.length

variable {Γ : Ctx} {F : Frame} {i : Nat} {t : Tm Γ (.atom i)}

theorem specialize_cost (ps : List (Trial Γ)) (v : ∀ p ∈ ps, Succeeds F t p) :
    cost (ps.map abstractGround) t ≤ ps.length * H F := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have e := ih (fun q h => v q (List.mem_cons_of_mem _ h))
    have g : heads (nf (sub (abstractGround p).give t)) ≤ H F :=
      Nat.le_trans (smaller_formal p t)
        (le_peak (List.mem_map.mpr ⟨_,(v p List.mem_cons_self).in_pool,rfl⟩))
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at e ⊢
    omega

theorem sample (F : Frame) (t : Tm Γ (.atom i)) :
    ∃ ps : List (Trial Γ), ps.length ≤ casesAt F Γ ∧ cost ps t ≤ ps.length * H F ∧
      ∀ v, Matches ps t v → Keep F (Fixed Γ) t v := by
  let R (k : Assignment F.Base (Ground.higher Γ)) (p : Trial Γ) :=
    @key _ F p = @k ∧ Succeeds F t p
  obtain ⟨ps,b,u,q⟩ := Positive.sample (F.environments (Ground.higher Γ)).rows R
  refine ⟨ps.map abstractGround,by rw [List.length_map]; exact b,?_,?_⟩
  · rw [List.length_map]
    exact specialize_cost ps (fun r m => (u r m).choose_spec.2)
  · intro v h
    apply ground_keep
    intro r _ s
    obtain ⟨p,j,e,_⟩ := q (key F r) (Table.covers _ _) ⟨r,rfl,s⟩
    exact restore e (h _ (List.mem_map_of_mem j))

end Matching.Visit
