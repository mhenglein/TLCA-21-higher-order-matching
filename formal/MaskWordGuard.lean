import MaskWordTrace

/-! Retaining all raw endpoints along the actual operator chain suffices
to recompute both permutation checks. -/
namespace Matching.MaskWord

variable {n m k : Nat} {f r : Word n}

def sample (w : Word n) : List (Probe n) → List (Test n)
  | [] => []
  | p :: ps => cells.map (fun z => (pick p (chain w ps) z,z)) ++ sample w ps

theorem sample_size (w : Word n) (l : List (Probe n)) :
    (sample w l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [sample,List.length_append,List.length_map,ih,List.length_cons]
    rw [Nat.mul_succ,Nat.add_comm]
    rfl

theorem recompute {w : Word n} {t : Tape n} {l : List (Probe n)}
    (p : Matches w t (sample w l)) : chain w l = chain (pureWord t) l := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    have e := ih (fun _ h => p _ (List.mem_append_right _ h))
    rw [chain,chain,← e]
    funext z
    simp only [step,pure_read]
    exact p _ (List.mem_append_left _ (List.mem_map.mpr ⟨z,by_cell z,rfl⟩))

def Split (m n : Nat) :=
  ∃ (s t : Tape n) (L : List (Tape n)), L.length = m ∧
    s ++ L.flatten ++ t = List.finRange n ∧
    s ++ L.reverse.flatten ++ t = (List.finRange n).reverse

theorem two_orders (big : 16*n - 4 ≤ k) (pos : 2 ≤ n)
    (p : check (List.finRange n) f = goal)
    (q : check (List.finRange n).reverse r = goal) (h : Fits m k f r) :
    Split m n := by
  have fit : 4 + (sample f (probes (List.finRange n))).length +
      (sample r (probes (List.finRange n).reverse)).length ≤ k := by
    rw [sample_size,sample_size,size,size,List.length_reverse,List.length_finRange]
    omega
  obtain ⟨s,t,L,len,u,v⟩ := h _ _ fit
  refine ⟨s,t,L,len,?_,?_⟩
  · apply (prints (List.nodup_finRange n) (fun i _ => List.mem_finRange i)).mp
    rw [check,← recompute u]
    exact p
  · apply (prints (reverse_unique (List.nodup_finRange n))
      (fun i _ => List.mem_reverse.mpr (List.mem_finRange i))).mp
    rw [check,← recompute v]
    exact q

end Matching.MaskWord
