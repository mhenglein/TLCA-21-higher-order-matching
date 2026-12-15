import MaskWord

/-! Singleton counts and counts before the next letter specify a permutation. -/
namespace Matching.MaskWord

abbrev Probe (n : Nat) := Fin n × Option (Fin n)

variable {n : Nat} {i j : Fin n} {l w : Tape n}

def edge (i : Fin n) : Tape n → List (Probe n)
  | [] => []
  | j :: _ => [(i,some j)]

def probes : Tape n → List (Probe n)
  | [] => []
  | i :: l => (i,none) :: (edge i l ++ probes l)

def tally (p : Probe n) : Tape n → Nat
  | [] => 0
  | x :: xs =>
    if p.2 = some x then 0 else if p.1 = x then tally p xs + 1 else tally p xs

def Full (l w : Tape n) := ∀ p ∈ probes l, tally p w = 1

theorem size (l : Tape n) : (probes l).length = 2 * l.length - 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [probes,List.length_cons,List.length_append,ih]
    cases l <;> simp only [edge,List.length_nil,List.length_cons] <;> omega

theorem probe_in {p : Probe n} (h : p ∈ probes l) :
    p.1 ∈ l ∧ ∀ j, p.2 = some j → j ∈ l := by
  induction l with
  | nil => cases h
  | cons i l ih =>
    rw [probes,List.mem_cons,List.mem_append] at h
    rcases h with rfl | h | h
    · exact ⟨List.mem_cons_self,fun _ e => by cases e⟩
    · cases l with
      | nil => cases h
      | cons j l =>
        obtain rfl := List.mem_singleton.mp h
        exact ⟨List.mem_cons_self,fun _ e => by cases e; simp⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,fun _ e => List.mem_cons_of_mem _ ((ih h).2 _ e)⟩

theorem previous (h : j ∈ l) : ∃ x, (x,some j) ∈ probes (i :: l) := by
  induction l generalizing i with
  | nil => cases h
  | cons x l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨i,by simp [probes,edge]⟩
    · obtain ⟨y,m⟩ := ih (i := x) h
      exact ⟨y,List.mem_cons_of_mem _ (List.mem_append_right _ m)⟩

theorem ignore_first (h : i ∉ l) {p : Probe n} (u : p ∈ probes l) :
    tally p (i :: w) = tally p w := by
  obtain ⟨m,v⟩ := probe_in u
  have z : p.1 ≠ i := by intro e; exact h (e ▸ m)
  have t : p.2 ≠ some i := fun e => h (v _ e)
  simp only [tally,ite_eq_right t,ite_eq_right z]

theorem absent : tally (i,none) l = 0 ↔ i ∉ l := by
  induction l with
  | nil => simp [tally]
  | cons j l ih =>
    by_cases e : i = j
    · simp [tally,e]
    · simp [tally,e,ih]

theorem all_one (h : l.Nodup) : Full l l := by
  induction l with
  | nil => intro p m; cases m
  | cons i l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    intro p m
    rw [probes,List.mem_cons,List.mem_append] at m
    rcases m with rfl | m | m
    · simp [tally,absent.mpr u]
    · cases l with
      | nil => cases m
      | cons j l =>
        obtain rfl := List.mem_singleton.mp m
        have ne : j ≠ i := by intro e; cases e; exact u List.mem_cons_self
        simp [tally,ne]
    · exact (ignore_first u m).trans (ih v p m)

theorem identified (h : l.Nodup) (sub : w ⊆ l) (ok : Full l w) : w = l := by
  induction l generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons _ _ => cases sub List.mem_cons_self
  | cons i l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    have e := ok (i,none) List.mem_cons_self
    cases w with
    | nil => cases e
    | cons j w =>
      have eq : j = i := by
        rcases List.mem_cons.mp (sub List.mem_cons_self) with a | m
        · exact a
        obtain ⟨x,r⟩ := previous (i := i) m
        have z := ok _ r
        simp [tally] at z
      subst j
      simp [tally] at e
      have no : i ∉ w := absent.mp e
      refine congrArg (List.cons i) (ih v ?_ ?_)
      · intro j m
        rcases List.mem_cons.mp (sub (List.mem_cons_of_mem _ m)) with rfl | m
        · exact (no m).elim
        · exact m
      · intro p m
        exact (ignore_first u m).symm.trans (ok _ (List.mem_cons_of_mem _ (List.mem_append_right _ m)))

end Matching.MaskWord
