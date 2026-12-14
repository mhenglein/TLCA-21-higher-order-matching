import SegmentMask

namespace Matching.Segment

open Matching.Examples (A)
open Loft.Limit (D J S K Y)
open Profile (Mask Keeps full enable left)

variable {Γ Δ Ξ : Ctx} {a : Ty} {n j : Nat}

open Visibility (heads)

theorem on_iff (m : Mask) (n j : Nat) :
    allOn m n j = true ↔ ∀ i, j ≤ i → i ≤ j+n → m i = true := by
  induction n generalizing j with
  | zero =>
    constructor
    · intro h i g p
      rw [show i = j by omega]
      exact h
    · exact fun h => h j (Nat.le_refl _) (Nat.le_refl _)
  | succ n ih =>
    rw [allOn,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨p,q⟩ i g t
      by_cases e : i = j
      · exact e.symm ▸ p
      · exact q _ (by omega) (by omega)
    · exact fun h => ⟨h j (by omega) (by omega),fun i g t => h i (by omega) (by omega)⟩

def Supports (n : Nat) (L : List Nat) :=
  ∀ m, Keeps m L → Conv (asked full n) (asked m n)

theorem covers (n : Nat) (L : List Nat) :
    Supports n L ↔ ∀ i, i ≤ n → i ∈ L := by
  constructor
  · intro h i p
    have y := (iff_on _ _).mp (h (enable L) (fun _ r => decide_eq_true r))
    exact of_decide_eq_true ((on_iff _ _ _).mp y i (Nat.zero_le _) (by omega))
  · intro h m g
    exact (iff_on _ _).mpr ((on_iff _ _ _).mpr (fun i _ r => g _ (h _ (by omega))))

theorem lower {L : List Nat} (h : Supports n L) : n+1 ≤ L.length := by
  have s : List.range (n+1) ⊆ L :=
    fun i k => (covers _ _).mp h _ (Nat.le_of_lt_succ (List.mem_range.mp k))
  simpa using List.nodup_range.length_le_of_subset s

theorem no_bound (f : Nat → Nat) :
    ∃ n, Long (candidate full n) ∧ heads (nf (asked full n)) = 3 ∧
      ∀ L, Supports n L → f (heads (nf (asked full n))) < L.length := by
  let n := f 3
  have v : heads (nf (asked full n)) = 3 := by rw [(yes n).same_nf]; rfl
  refine ⟨n,form _,v,?_⟩
  intro L h
  rw [v]
  exact lower h

end Matching.Segment
