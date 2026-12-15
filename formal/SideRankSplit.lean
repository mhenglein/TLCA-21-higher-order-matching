import Init

/-! The count for rank r stops just before the first larger rank.
A schedule imposes that condition again at every subsequent position. -/
namespace Matching.Side

def prefixCount (r : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => if r < a then 0 else if a = r then prefixCount r xs + 1 else prefixCount r xs

inductive Schedule (P B : Nat → Nat) : Nat → List Nat → Prop
  | nil {z} : Schedule P B z []
  | cons {z a xs} : (∀ r, prefixCount r (a :: xs) ≤ P z) →
      Schedule P B (B z) xs → Schedule P B z (a :: xs)

variable {P B : Nat → Nat} {x y z r : Nat} {xs : List Nat}

theorem Schedule.raise (h : Schedule P B x xs) (l : x ≤ y)
    (p : ∀ {a b}, a ≤ b → P a ≤ P b) (b : ∀ {a c}, a ≤ c → B a ≤ B c) :
    Schedule P B y xs := by
  induction h generalizing y with
  | nil => exact .nil
  | cons u _ ih => exact .cons (fun i => Nat.le_trans (u i) (p l)) (ih (b l))

theorem Schedule.count_le (h : Schedule P B z xs) (i : Nat) : prefixCount i xs ≤ P z := by
  cases h with
  | nil => exact Nat.zero_le _
  | cons u _ => exact u i

theorem prefixCount_append (i : Nat) (us vs : List Nat) :
    prefixCount i us ≤ prefixCount i (us ++ vs) := by
  induction us with
  | nil => exact Nat.zero_le _
  | cons a us ih =>
    rw [List.cons_append,prefixCount,prefixCount]
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.succ_le_succ ih
      · exact ih

def advance (B : Nat → Nat) : Nat → Nat → Nat
  | 0, z => z
  | n+1, z => advance B n (B z)

theorem advance_mono (q : ∀ a, a ≤ B a) (l : x ≤ y) (z : Nat) :
    advance B x z ≤ advance B y z := by
  have next (n : Nat) : ∀ w, advance B n w ≤ advance B (n+1) w := by
    induction n with
    | zero => exact q
    | succ _ ih => exact fun w => ih (B w)
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (next _ z)

/-- Split at the first maximum. The prefix and the remaining suffix
both inherit the schedule, with the suffix starting after the maximum. -/
theorem Schedule.split_max (h : Schedule P B z xs) (m : ∀ a ∈ xs, a ≤ r) :
    (∀ a ∈ xs, a < r) ∨
    ∃ us vs, xs = us ++ r :: vs ∧ (∀ a ∈ us, a < r) ∧
      Schedule P B z us ∧ Schedule P B (advance B (us.length+1) z) vs ∧
      prefixCount r xs = prefixCount r vs + 1 := by
  induction h with
  | nil => exact .inl (by simp)
  | @cons z a xs c h ih =>
    have l := m a List.mem_cons_self
    by_cases e : a = r
    · subst a
      exact .inr ⟨[],xs,rfl,by simp,.nil,h,by simp [prefixCount]⟩
    have t : a < r := Nat.lt_of_le_of_ne l e
    have extend {us : List Nat} (u : ∀ b ∈ us, b < r) : ∀ b ∈ a :: us, b < r := by
      intro b w
      rcases List.mem_cons.mp w with rfl | g
      · exact t
      · exact u b g
    rcases ih (fun b u => m b (List.mem_cons_of_mem _ u)) with u | ⟨us,vs,rfl,v,w,g,j⟩
    · exact .inl (extend u)
    · refine .inr ⟨a :: us,vs,rfl,extend v,.cons (fun i => ?_) w,g,?_⟩
      · exact Nat.le_trans (prefixCount_append i (a :: us) (r :: vs)) (c i)
      · rw [prefixCount,ite_eq_right (Nat.not_lt.mpr l),ite_eq_right e,j]

end Matching.Side
