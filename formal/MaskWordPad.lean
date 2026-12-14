import MaskWordCut

/-! Pad the common shorter word to the arity of the second given. -/
namespace Matching.MaskWord

variable {m n : Nat}

def pad (x : Vec n) : Option (Fin n) → U
  | none => id
  | some i => x i

theorem padding (l : Tape n) (h : l.length ≤ m) :
    ∃ s : Fin m → Option (Fin n), (List.finRange m).filterMap s = l := by
  induction m generalizing l with
  | zero =>
    have e : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨Fin.elim0,e.symm⟩
  | succ m ih =>
    cases l with
    | nil =>
      obtain ⟨s,e⟩ := ih [] (Nat.zero_le _)
      refine ⟨push none s,?_⟩
      rw [List.finRange_succ,List.filterMap_cons,List.filterMap_map]
      exact e
    | cons i l =>
      obtain ⟨s,e⟩ := ih l (Nat.le_of_succ_le_succ h)
      refine ⟨push (some i) s,?_⟩
      rw [List.finRange_succ,List.filterMap_cons,List.filterMap_map]
      exact congrArg (List.cons i) e

theorem pad_play (x : Vec n) (s : Fin m → Option (Fin n)) (l : Tape m) (z : B) :
    play (fun i => pad x (s i)) l z = play x (l.filterMap s) z := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.filterMap_cons,play,ih]
    cases s i <;> rfl

theorem simulate (r : Row) (x : Vec n) (z : B) {s : Fin m → Option (Fin n)}
    {l : Tape n} (h : (List.finRange m).filterMap s = l) :
    feed (G m r) (fun i => pad x (s i)) z = run r x l z := by
  rw [act,run,pad_play,run]
  unfold order
  split
  · rw [List.filterMap_reverse,h]
  · rw [h]

end Matching.MaskWord
