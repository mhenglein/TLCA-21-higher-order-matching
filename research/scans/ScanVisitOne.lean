import ScanVisitWidth

namespace Matching.Scan.Visit

open TraceCut (Trial params wrap supply trial Fits Sample Ordered Marked visits Tape Word
  quiet mute silent)
open Positive (Args Probe fill)
open TypedSpines (arrows)
open HOM (Inputs Query)
variable {L : Type} {ts : List GT} {Γ Δ : Ctx} {a b : Ty} {n : Nat}
open HOM.PCP (Input reduce alphabet constraints)
open HOM.Computability (Data Eval)
open HOM.Computability.Printing (bitsCode)

/-- One particular row suffices for every marked term. The prefix
comparison includes all repetitions, even before deduplication. -/
def First (i : Nat) (ps : List (Trial Γ)) :=
  ∃ r rs, ps = r :: rs ∧ ∀ t : Marked Γ i, ∀ q ∈ ps, visits r t <+: visits q t

def Group (i : Nat) (ps : List (Trial Γ)) :=
  First i ps ∧ Ordered i ps ∧ ∀ r ∈ ps, TraceCut.group i ps r = ps

theorem group_of_common (i : Nat) (ps : List (Trial Γ)) (r : Trial Γ) (e : ps = r :: ps.tail)
    (h : ∀ q ∈ ps, Common r q) : Group i ps := by
  classical
  have m : r ∈ ps := by rw [e]; exact List.mem_cons_self
  have o := ordered ps r m h i
  refine ⟨⟨r,_,e,fun _ _ v => before_word (h _ v) _⟩,o,?_⟩
  intro q v
  have k : ps ⊆ TraceCut.group i ps q :=
    TraceCut.inside (TraceCut.of_ordered o) (fun _ g => g) v
  apply List.filter_eq_self.mpr
  intro p z
  exact decide_eq_true (TraceCut.member.mp (k z)).2

theorem one_group (p : Input) (i : Nat) : Group i (trials (reduce p)) := by
  let ls := alphabet p
  exact group_of_common i _ (trial (probe ((anchor _).row ls))) rfl
    (all ls (by simp [ls,alphabet]) (constraints p))

def Demands (ps : List (Trial Γ)) (t : Tm Γ (.atom n)) :=
  ∃ r rs, ps = r :: rs ∧ nf (sub r.give t) = .con 0 ∧
    ∀ q ∈ rs, nf (sub q.give t) = .app O (.con 1) (.con 0)

theorem goal {r : HOM.Row ts} :
    nf (item r).goal = if r.target then .app O (.con 1) (.con 0) else .con 0 := by
  cases r with | mk xs b => cases b <;> rfl

theorem demands (p : Input) (t : Body (kind (reduce p).parameters))
    (h : SolvesRows (reduce p) t) : Demands (trials (reduce p)) t := by
  let rs := (reduce p).equations
  let r := (anchor _).row (alphabet p)
  let ys := rs.tail.map fun x => trial (probe x)
  refine ⟨trial (probe r),ys,rfl,h r List.mem_cons_self,?_⟩
  intro q e
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp e
  have j := List.mem_map_of_mem (f := HOM.Row.target) k
  rw [List.map_tail,show rs.map HOM.Row.target = _ from HOM.PCP.reduction_targets p,
    List.tail_cons] at j
  rw [h v (List.mem_of_mem_tail k),goal,(List.mem_replicate.mp j).2]
  rfl

end Matching.Scan.Visit
