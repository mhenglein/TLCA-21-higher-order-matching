import MaskWordRows

/-! A single pair of equal cuts in all selected rows, including reverse rows. -/
namespace Matching.MaskWord

variable {m n k : Nat}

def vectors : (m : Nat) → List (Fin m → B)
  | 0 => [Fin.elim0]
  | m+1 => (vectors m).flatMap (fun x => cells.map (fun z => push z x))

theorem vectors_size (m : Nat) : (vectors m).length = 4^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [vectors,List.length_flatMap,List.length_map,List.map_const',
      List.sum_replicate_nat,ih,Nat.pow_succ]
    rfl

theorem vectors_mem (f : Fin m → B) : f ∈ vectors m := by
  induction m with
  | zero => exact List.mem_singleton.mpr (by funext i; exact Fin.elim0 i)
  | succ m ih =>
    exact List.mem_flatMap.mpr ⟨_,ih (fun i => f i.succ),
      List.mem_map.mpr ⟨_,by_cell (f 0),push_tail f⟩⟩

theorem repeat_cut (f : Nat → Fin m → B) (small : m ≤ k) (big : 4^k ≤ n) :
    ∃ s t, s < t ∧ t ≤ n ∧ f s = f t := by
  let l := (List.range (n+1)).map f
  apply Classical.byContradiction
  intro no
  have un : l.Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt e
    simp only [List.getElem_range] at e
    rw [List.length_range] at hj
    exact no ⟨i,j,lt,by omega,e⟩
  have h := un.length_le_of_subset (l₂ := vectors m) (fun _ _ => vectors_mem _)
  rw [vectors_size,show l.length = n+1 by simp [l]] at h
  have u : 4^m ≤ 4^k := Nat.pow_le_pow_right (by decide) small
  omega

def cut (t : Row) (x : Vec n) (z : B) (j : Nat) : B :=
  if t = .minus then play x ((List.finRange n).take j).reverse z
  else play x ((List.finRange n).drop j) (after t z)

def erase (n s t : Nat) := (List.finRange n).take s ++ (List.finRange n).drop t

theorem shorten {s t : Nat} {r : Row} {x : Vec n} {z : B}
    (h : cut r x z s = cut r x z t) :
    feed (G n r) x z = run r x (erase n s t) z := by
  rw [act]
  unfold run order erase
  unfold cut at h
  by_cases u : r = .minus
  · subst r
    simp only [ite_true,List.reverse_append,join,after,id] at h ⊢
    rw [h,← join,← List.reverse_append,List.take_append_drop]
  · simp only [ite_eq_right u,join] at h ⊢
    rw [← h,← join,List.take_append_drop]

theorem small_word (small : m ≤ k) (big : 4^k ≤ n) (r : Fin m → Row)
    (x : Fin m → Vec n) (z : Fin m → B) :
    ∃ l : Tape n, l.length < n ∧ ∀ i, feed (G n (r i)) (x i) (z i) = run (r i) (x i) l (z i) := by
  obtain ⟨s,t,p,u,e⟩ := repeat_cut (fun j i => cut (r i) (x i) (z i) j) small big
  refine ⟨erase n s t,?_,fun i => shorten (congrFun e i)⟩
  simp only [erase,List.length_append,List.length_take,List.length_drop,List.length_finRange]
  omega

end Matching.MaskWord
