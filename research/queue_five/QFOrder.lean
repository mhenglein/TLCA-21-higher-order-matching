import QFWord

/-! # What it means to score exactly one -/

namespace Matching.Adversary.Five

variable {C : Type}

theorem one_product (n m : Nat) :
    n * m = 1 ↔ n = 1 ∧ m = 1 :=
  ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h,Nat.eq_one_of_mul_eq_one_left h⟩,
   by rintro ⟨rfl,rfl⟩; rfl⟩

theorem upto_count (n : Nat) (w : List Nat) : upto n none w = w.count n := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases h : x = n <;> simp [upto,h,ih]

theorem upto_absent {n : Nat} {w : List Nat} (h : n ∉ w) (l : Option Nat) :
    upto n l w = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have e : x ≠ n := fun a => h (a ▸ List.mem_cons_self)
    simp [upto,e,ih (fun a => h (.tail _ a))]

def retain (xs w : List Nat) := w.filter (fun i => decide (i ∈ xs))

@[simp] theorem retain_nil (xs : List Nat) : retain xs [] = [] := rfl

theorem retain_yes {x : Nat} {xs : List Nat} (h : x ∈ xs) (w : List Nat) :
    retain xs (x :: w) = x :: retain xs w :=
  List.filter_cons_of_pos (decide_eq_true h)

theorem retain_no {x : Nat} {xs : List Nat} (h : x ∉ xs) (w : List Nat) :
    retain xs (x :: w) = retain xs w := by
  simp [retain,h]

theorem retain_head {x : Nat} {xs w : List Nat} (h : x ∉ xs) :
    retain (x :: xs) w = xs ↔ x ∉ w ∧ retain xs w = xs := by
  have drop (a : x ∉ w) : retain (x :: xs) w = retain xs w := by
    apply List.filter_congr
    intro i hi
    have ne : i ≠ x := by rintro rfl; exact a hi
    simp [ne]
  constructor
  · intro e
    have a : x ∉ w := by
      intro hw
      have m : x ∈ retain (x :: xs) w := List.mem_filter.mpr ⟨hw,by simp⟩
      exact h (e ▸ m)
    exact ⟨a,(drop a).symm.trans e⟩
  · rintro ⟨a,e⟩
    exact (drop a).trans e

theorem ordered_step {n : Nat} {xs : List Nat} (h : n ∉ xs) (w : List Nat) :
    factor n xs.head? w = 1 ∧ retain xs w = xs ↔
    retain (n :: xs) w = n :: xs := by
  induction w with
  | nil => simp [factor,upto]
  | cons x w ih =>
    by_cases e : x = n
    · subst x
      have a : some n ≠ xs.head? :=
        fun b => h (List.mem_of_mem_head? b.symm)
      rw [retain_no h,retain_yes List.mem_cons_self,List.cons.injEq,retain_head h,
        factor,one_product,upto_count,List.count_cons_self,upto]
      simp only [ite_eq_right a,↓reduceIte,true_and]
      constructor
      · rintro ⟨⟨_,b⟩,c⟩
        exact ⟨List.count_eq_zero.mp (Nat.succ.inj b),c⟩
      · rintro ⟨b,c⟩
        exact ⟨⟨by rw [upto_absent b],by rw [List.count_eq_zero.mpr b]⟩,c⟩
    · by_cases a : x ∈ xs
      · rw [retain_yes a,retain_yes (List.mem_cons_of_mem _ a)]
        constructor
        · rintro ⟨b,c⟩
          have d : some x = xs.head? := congrArg List.head? c
          simp [factor,upto,d] at b
        · intro b
          exact False.elim (e (List.cons.inj b).1)
      · have b : x ∉ n :: xs := by simp [a,e]
        have d : some x ≠ xs.head? := fun z => a (List.mem_of_mem_head? z.symm)
        rw [retain_no a,retain_no b]
        simpa [factor,upto,d,e] using ih

def Correct (ord : Bool) (xs w : List Nat) :=
  if ord then retain xs w = xs else ∀ n ∈ xs, w.count n = 1

theorem correct_step {n : Nat} {xs w : List Nat} (h : n ∉ xs) (ord : Bool) :
    factor n (if ord then xs.head? else none) w = 1 ∧ Correct ord xs w ↔
    Correct ord (n :: xs) w := by
  cases ord with
  | false => simp [Correct,factor,upto_count,one_product]
  | true => exact ordered_step h w

theorem correct_ignore {xs w u : List Nat} (h : ∀ i ∈ u, i ∉ xs) (ord : Bool) :
    Correct ord xs (u ++ w) ↔ Correct ord xs w := by
  cases ord with
  | false =>
    have e (i) (m : i ∈ xs) : u.count i = 0 :=
      List.count_eq_zero.mpr (fun b => h _ b m)
    simp only [Correct,Bool.false_eq_true,↓reduceIte,List.count_append]
    exact forall_congr' (fun i => forall_congr' (fun a => by rw [e i a,Nat.zero_add]))
  | true =>
    have e : retain xs u = [] := by simpa [retain,List.filter_eq_nil_iff] using h
    change (retain xs (u ++ w) = xs) ↔ _
    rw [show retain xs (u ++ w) = retain xs u ++ retain xs w from List.filter_append _ _,
      e,List.nil_append]
    rfl

theorem fresh_name (r : Test C) (n : Nat) (l : List (Event C)) :
    n ∉ names r (n+1) l :=
  fun q => Nat.lt_irrefl n (names_later r (n+1) l n q)

theorem names_nodup (r : Test C) (n : Nat) (l : List (Event C)) :
    (names r n l).Nodup := by
  induction l generalizing n with
  | nil => exact .nil
  | cons e l ih =>
    cases e with
    | give c =>
      rw [names]
      split
      · exact List.nodup_cons.mpr ⟨fresh_name _ _ _,ih _⟩
      · exact ih _
    | take => exact ih n

theorem points_one (r : Test C) (n : Nat) (l : List (Event C)) (h : ScopedEvents n l) :
    points r n l = 1 ↔ Correct r.ordered (names r n l) (calls r l) := by
  induction l generalizing n with
  | nil => cases e : r.ordered <;> simp [points,names,calls,Correct,retain]
  | cons e l ih =>
    cases e with
    | give c =>
      rw [points,names,calls]
      split
      · rw [one_product,ih (n+1) h]
        exact correct_step (fresh_name r n l) _
      · exact ih (n+1) h
    | take c w =>
      rw [points,names,calls,ih n h.2]
      split
      · symm
        apply correct_ignore
        intro i a b
        exact Nat.not_lt.mpr (names_later r n l i b) (h.1 i a)
      · rfl

end Matching.Adversary.Five
