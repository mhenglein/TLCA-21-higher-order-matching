import ScanJoin
import Probes

namespace Matching.Scan.Pool

theorem contains (x y : Tm [] O) :
    (frame x).pool ⊆ (frame (pair x y)).pool ∧
    (frame y).pool ⊆ (frame (pair x y)).pool := by
  change (nf x).parts ⊆ (Code.app O (.app O (.con 2) (nf x)) (nf y)).parts ∧
    (nf y).parts ⊆ (Code.app O (.app O (.con 2) (nf x)) (nf y)).parts
  simp only [Code.parts]
  exact ⟨fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_append_right _ h))),
    fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)⟩

theorem entry {a : Ty} (rs : List (Row a)) (r : Row a) (h : r ∈ rs) :
    nf r.goal ∈ (frame (right rs)).pool := by
  induction rs with
  | nil => cases h
  | cons x xs ih =>
    rw [right]
    rcases List.mem_cons.mp h with rfl | k
    · exact (contains _ _).1 ((contains r.goal r.goal).2 (Code.held _))
    · exact (contains _ _).2 (ih k)

/-- Count right edges only, so the sizes of individual targets do not matter. -/
def level : Code → Nat
  | .app _ _ t => level t + 1
  | _ => 0

theorem level_right {a : Ty} (rs : List (Row a)) :
    level (nf (right rs)) = rs.length := by
  induction rs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem covers {a : Ty} (rs : List (Row a)) (n : Nat) (h : n ≤ rs.length) :
    ∃ t ∈ (frame (right rs)).pool, level t = n := by
  induction rs with
  | nil => exact ⟨_,Code.held _,(Nat.eq_zero_of_le_zero h).symm⟩
  | cons r rs ih =>
    rcases Nat.eq_or_lt_of_le h with e | l
    · exact ⟨_,Code.held _,(level_right _).trans e.symm⟩
    · obtain ⟨t,u,k⟩ := ih (Nat.le_of_lt_succ l)
      exact ⟨t,(contains _ _).2 u,k⟩

def score (F : Frame) (a : Ty) (k : Positive.Key F a) : Nat :=
  match k.1 (F.denote (spare [] a)) k.2 with
  | some t => level t.val
  | none => 0

theorem room {a : Ty} (rs : List (Row a)) :
    rs.length ≤ (Positive.keys (frame (right rs)) a).rows.length := by
  let F := frame (right rs)
  have sub : List.range rs.length ⊆ (Positive.keys F a).rows.map (score F a) := by
    intro n h
    obtain ⟨t,u,k⟩ := covers rs n (Nat.le_of_lt (List.mem_range.mp h))
    let key : Positive.Key F a := (fun _ _ => some ⟨t,u⟩,⟨0,Nat.succ_pos _⟩)
    exact List.mem_map.mpr ⟨key,(Positive.keys F a).covers key,k⟩
  simpa only [List.length_range,List.length_map] using List.nodup_range.length_le_of_subset sub

end Matching.Scan.Pool
