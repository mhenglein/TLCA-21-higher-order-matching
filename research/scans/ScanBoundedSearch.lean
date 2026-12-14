import Computability.Diagonal

namespace Matching.Scan

open HOM.PCP (Input Tile Solution)

def Short (p : Input) (n : Nat) :=
  ∃ ids : List (Fin p.length), ids.length ≤ n ∧ ids ≠ [] ∧
    ids.flatMap (fun i => p[i].upper.bits) = ids.flatMap (fun i => p[i].lower.bits)

theorem Short.solution {p : Input} {n : Nat} (h : Short p n) : Solution p := by
  obtain ⟨ids,_,k,e⟩ := h
  exact ⟨ids,k,e⟩

namespace Bounded

abbrev Words := List Bool × List Bool

def tracks (p : Input) (ids : List (Fin p.length)) : Words :=
  (ids.flatMap (fun i => p[i].upper.bits),ids.flatMap (fun i => p[i].lower.bits))

def prepend (t : Tile) (x : Words) : Words :=
  (t.upper.bits ++ x.1,t.lower.bits ++ x.2)

/-- A single round adds one tile to each shorter sequence, including
the empty sequence. Only nonempty sequences enter the output. -/
def round (p : Input) (xs : List Words) :=
  p.flatMap fun t => (([],[]) :: xs).map (prepend t)

def options (p : Input) : Nat → List Words
  | 0 => []
  | n+1 => round p (options p n)

theorem mem_options (p : Input) (n : Nat) (x : Words) :
    x ∈ options p n ↔
      ∃ ids : List (Fin p.length), ids.length ≤ n ∧ ids ≠ [] ∧ x = tracks p ids := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨ids,h,k,_⟩
      exact False.elim (k (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)))
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨t,m,y⟩ := List.mem_flatMap.mp h
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
      obtain ⟨w,u,rfl⟩ := List.mem_map.mp y
      rcases List.mem_cons.mp u with rfl|v
      · exact ⟨[i],Nat.succ_le_succ (Nat.zero_le _),List.cons_ne_nil _ _,rfl⟩
      obtain ⟨ids,l,_,rfl⟩ := (ih _).mp v
      exact ⟨i::ids,Nat.succ_le_succ l,List.cons_ne_nil _ _,rfl⟩
    · rintro ⟨ids,h,k,rfl⟩
      cases ids with
      | nil => exact False.elim (k rfl)
      | cons i ids =>
        refine List.mem_flatMap.mpr ⟨p[i],List.getElem_mem i.isLt,
          List.mem_map.mpr ⟨tracks p ids,?_,rfl⟩⟩
        by_cases e : ids = []
        · subst ids; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((ih _).mpr ⟨ids,Nat.le_of_succ_le_succ h,e,rfl⟩)

def test (x : Words) := x.1 == x.2

def search (p : Input) (n : Nat) := (options p n).any test

theorem search_iff (p : Input) (n : Nat) : search p n = true ↔ Short p n := by
  rw [search,List.any_eq_true]
  constructor
  · rintro ⟨x,m,h⟩
    obtain ⟨ids,k,v,rfl⟩ := (mem_options p n x).mp m
    exact ⟨ids,k,v,beq_iff_eq.mp h⟩
  · rintro ⟨ids,k,v,h⟩
    exact ⟨tracks p ids,(mem_options p n _).mpr ⟨ids,k,v,rfl⟩,beq_iff_eq.mpr h⟩

end Bounded
end Matching.Scan
