import OrderWordReset

/-! Unbounded width under a fixed outer term, even for one order. -/
namespace Matching.OrderWord

variable {Γ Δ : Ctx} {l : List (Letter Γ)} {h : Unary Γ}

def Single (h : Unary Γ) (s : Letter Γ → Tm Γ D) (l : List (Letter Γ)) :=
  Holds (read (twice l)) (rebuilt h s (twice l)) ∧
  ∀ x, Legal x → Conv (run x (twice l) leaf) deep →
    Conv (rebuilt h s (twice l) x leaf) deep

theorem recover_all {s : Letter Γ → Tm Γ D} (n : l.Nodup) (all : ∀ i, i ∈ l)
    (p : Single h s l) : ∀ i : Letter Γ, ∃ j, Conv (s j) (.var i) := by
  classical
  obtain ⟨B,b⟩ := blocks (fun i => twice_all (all i)) p.1
  have u : PassDeep (twice l) ((twice l).flatMap B) := by
    intro x g v
    exact (flatten (h := h) (twice l) b x leaf).symm.trans (p.2 x g v)
  intro i
  have f : i ∈ l.flatMap B := List.count_pos_iff.mp (by
    rw [once_in_blocks u n (all i)]; exact Nat.zero_lt_one)
  obtain ⟨j,_,e⟩ := List.mem_flatMap.mp f
  have r := separate n all u j
  have w : B j = [i] := by
    obtain ⟨x,y,q⟩ := List.mem_iff_append.mp e
    rw [q,List.length_append,List.length_cons] at r
    have z : x.length = 0 := by omega
    have t : y.length = 0 := by omega
    rwa [List.length_eq_zero_iff.mp z,List.length_eq_zero_iff.mp t] at q
  have a := b j
  rw [w] at a
  exact ⟨j,a.trans (Conv.eta (.var i)).symm⟩

theorem single_width (E : Sub Δ Γ) (d : Letter Γ → Tm Δ D)
    (n : l.Nodup) (all : ∀ i, i ∈ l) (p : Single h (fun i => sub E (d i)) l)
    {m : Nat} (fit : Fits m Δ) : Γ.length ≤ m * countFns Δ := by
  have z := recover_all n all p
  have g := retract E (fun i => d (Classical.choose (z i)))
    (fun i => Classical.choose_spec (z i)) h
  apply Nat.le_of_not_lt
  intro k
  exact Nat.not_lt_of_ge (Nat.le_trans g (upper fit)) (Nat.pow_lt_pow_right (by decide) k)

end Matching.OrderWord
