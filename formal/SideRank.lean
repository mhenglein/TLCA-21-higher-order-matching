import SideRankSplit

namespace Matching.Side

/-- Allow n occurrences of the maximum, separated by blocks of smaller
ranks. After each block charge its full allowance and one more step
before estimating the suffix at the resulting context size. -/
def blockBound (B lower : Nat → Nat) : Nat → Nat → Nat
  | 0, z => lower z
  | n+1, z => lower z + 1 + blockBound B lower n (advance B (lower z + 1) z)

def rankBound (P B : Nat → Nat) : Nat → Nat → Nat
  | 0, z => P z
  | r+1, z => blockBound B (rankBound P B r) (P z) z

variable {P B lower : Nat → Nat} {z r n : Nat} {xs : List Nat}

theorem Schedule.blocks (h : Schedule P B z xs) (m : ∀ a ∈ xs, a ≤ r)
    (u : prefixCount r xs ≤ n)
    (small : ∀ {w ys}, Schedule P B w ys → (∀ a ∈ ys, a < r) → ys.length ≤ lower w)
    (p : ∀ {a b}, a ≤ b → P a ≤ P b) (b : ∀ {a c}, a ≤ c → B a ≤ B c)
    (q : ∀ a, a ≤ B a) : xs.length ≤ blockBound B lower n z := by
  induction n generalizing z xs with
  | zero =>
    rcases h.split_max m with l | ⟨_,_,_,_,_,_,e⟩
    · exact small h l
    · omega
  | succ n ih =>
    rcases h.split_max m with l | ⟨us,vs,rfl,v,w,g,j⟩
    · have s := small h l
      rw [blockBound]
      omega
    · have s := small w v
      have k := g.raise (advance_mono q (Nat.succ_le_succ s) z) p b
      have t : ∀ a ∈ vs, a ≤ r :=
        fun a c => m a (List.mem_append_right _ (List.mem_cons_of_mem _ c))
      have e := ih k t (by omega)
      rw [List.length_append,List.length_cons,blockBound,Nat.add_comm vs.length 1,← Nat.add_assoc]
      exact Nat.add_le_add (Nat.succ_le_succ s) e

theorem length_zero (m : ∀ a ∈ xs, a ≤ 0) : xs.length = prefixCount 0 xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have e := Nat.eq_zero_of_le_zero (m a List.mem_cons_self)
    subst a
    have t := ih (fun b u => m b (List.mem_cons_of_mem _ u))
    simp [prefixCount,t]

theorem Schedule.length_le (h : Schedule P B z xs) (m : ∀ a ∈ xs, a ≤ r)
    (p : ∀ {a b}, a ≤ b → P a ≤ P b) (b : ∀ {a c}, a ≤ c → B a ≤ B c)
    (q : ∀ a, a ≤ B a) : xs.length ≤ rankBound P B r z := by
  induction r generalizing xs z with
  | zero =>
    rw [rankBound,length_zero m]
    exact h.count_le 0
  | succ r ih =>
    rw [rankBound]
    refine h.blocks m (h.count_le _) ?_ p b q
    intro w ys g l
    exact ih g (fun a c => Nat.le_of_lt_succ (l a c))

end Matching.Side
