import AdvSourceCode

/-! A prefix can be copied one symbol at a time. The zero bit marking
the boundary prevents copying from reaching the newly written data. -/
namespace Matching.Adversary.Source

open Queue (Machine Runs acceptsQueue)
variable {m n : Nat} {X Y : Type}

variable {a b x y z alphabet : Word} {q u v : Bits} {R : Rules}

def replace (x y : Word) : Rx := .seq (getBits (encode x)) (putBits (encode y))

def copyOne (alphabet : Word) : Rx := choose (fun i => replace [i] [i]) alphabet

def copying (alphabet : Word) : Rx := .star (copyOne alphabet)

theorem replace_iff :
    Using (replace x y) (tape a b) q ↔ ∃ v, a = x ++ v ∧ q = tape v (b ++ y) := by
  rw [replace,seq_iff]
  constructor
  · rintro ⟨u,s,t⟩
    obtain ⟨v,e,rfl⟩ := tape_prefix.mp (get_bits.mp s)
    exact ⟨v,e,(put_bits.mp t).symm.trans (tape_put _ _ _)⟩
  · rintro ⟨v,rfl,rfl⟩
    exact ⟨tape v b,get_bits.mpr (tape_append _ _ _),put_bits.mpr (tape_put _ _ _)⟩

theorem copy_iff :
    Using (copyOne alphabet) (tape a b) q ↔
      ∃ i ∈ alphabet, ∃ v, a = i :: v ∧ q = tape v (b ++ [i]) := by
  simp only [copyOne,choose_iff,replace_iff,List.singleton_append]

theorem copy_forward (h : Path (Using (copyOne alphabet)) u q) :
    ∀ a b, u = tape a b → ∃ x v, a = x ++ v ∧ x ⊆ alphabet ∧ q = tape v (b ++ x) := by
  induction h with
  | stop =>
    intro a b e
    exact ⟨[],a,rfl,List.nil_subset _,by rw [List.append_nil,e]⟩
  | next h _ ih =>
    rintro a b rfl
    obtain ⟨i,k,v,rfl,rfl⟩ := copy_iff.mp h
    obtain ⟨x,y,rfl,l,e⟩ := ih v (b ++ [i]) rfl
    exact ⟨i :: x,y,rfl,List.cons_subset.mpr ⟨k,l⟩,by simpa using e⟩

theorem copy_backward (h : x ⊆ alphabet) :
    Path (Using (copyOne alphabet)) (tape (x ++ y) b) (tape y (b ++ x)) := by
  induction x generalizing b with
  | nil => rw [List.append_nil,List.nil_append]; exact .stop
  | cons i x ih =>
    obtain ⟨k,l⟩ := List.cons_subset.mp h
    refine .next (copy_iff.mpr ⟨i,k,x ++ y,rfl,rfl⟩) ?_
    simpa using ih (b := b ++ [i]) l

theorem copying_iff :
    Using (copying alphabet) (tape a b) q ↔
      ∃ x v, a = x ++ v ∧ x ⊆ alphabet ∧ q = tape v (b ++ x) := by
  rw [copying,star_iff]
  constructor
  · exact fun h => copy_forward h _ _ rfl
  · rintro ⟨x,v,rfl,h,rfl⟩
    exact copy_backward h

end Matching.Adversary.Source
