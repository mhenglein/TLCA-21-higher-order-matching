import AdvToken

/-! The literal register passes all local checks. On singleton
rows it returns the entry named by the slot colour. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

theorem fold_one {f : D → Level} {l : List D} (p : ∀ i ∈ l, f i = one) :
    fold Level.mul one f l = one := by
  induction l with
  | nil => rfl
  | cons _ _ h =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp p
    exact (mul_cold _ _).mpr ⟨a,h b⟩

theorem fold_at {f : D → Level} {l : List D} {j : D} (k : j ∈ l) (h : l.Nodup)
    (p : ∀ i ∈ l, i ≠ j → f i = one) : fold Level.mul one f l = f j := by
  induction l with
  | nil => cases k
  | cons i l ih =>
    obtain ⟨z,b⟩ := List.nodup_cons.mp h
    obtain ⟨x,y⟩ := List.forall_mem_cons.mp p
    rw [fold]
    rcases List.mem_cons.mp k with rfl|a
    · rw [fold_one (fun t s => y t s (by rintro rfl; exact z s))]
      cases f j <;> rfl
    · rw [x (by rintro rfl; exact z a),ih a b y]
      cases f j <;> rfl

theorem singleton_port {m : Mode (Fin d)} (h : Single m) (i : Fin d) (x) :
    port m i x = x i := by
  apply (fold_at (List.mem_finRange i) (List.nodup_finRange _) ?_).trans
  · rw [select,if_pos ((single_bit h _ _).mpr rfl)]
  · exact fun j _ k => if_neg (fun a => k ((single_bit h _ _).mp a))

theorem same_port (c : Fin d) : other c (port (.same c) c) two = one := by
  apply fold_one
  intro i _
  by_cases h : i = c
  · simp [select,bit,rest,h,off]
  · simp [select,bit,h]

theorem group_port (c i : Fin d) : paired c (port (.group c) i) = one := by
  by_cases e : i = c
  · subst i
    have k : other c (port (.group c) c) two = one := by
      apply fold_one
      intro i _
      by_cases h : i = c
      · simp [select,bit,rest,h,off]
      · simp [select,bit,h]
    unfold paired
    rw [k]
    apply fold_one
    intro i _
    unfold select only
    split
    · dsimp only
      split <;> rfl
    · rfl
  · apply fold_one
    intro j _
    by_cases h : j = c
    · simp [select,bit,h,e]
    · simp [select,bit,h,e,only,off]

end Matching.Adversary.Arena.Code
