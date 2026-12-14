import AdvSourceCopy

/-! One complete phase copies a left context, replaces an occurrence
of a rule, copies the rest and moves the separator back to the end.
Rules with an empty input or an empty output are allowed. -/
namespace Matching.Adversary.Source

open Queue (Machine Runs acceptsQueue)
variable {m n : Nat} {X Y : Type}

variable {a b x y z alphabet : Word} {q u v : Bits} {R : Rules}

def Step (R : Rules) (a b : Word) :=
  ∃ x y r, r ∈ R ∧ a = x ++ r.1 ++ y ∧ b = x ++ r.2 ++ y

def rotate : Rx := .seq (getBits [false]) (putBits [false])

def applyRule (R : Rules) : Rx := choose (fun r => replace r.1 r.2) R

def phase (alphabet : Word) (R : Rules) : Rx :=
  .seq (copying alphabet) (.seq (applyRule R) (.seq (copying alphabet) rotate))

theorem rotate_iff :
    Using rotate (tape a b) q ↔ a = [] ∧ q = tape b [] := by
  rw [rotate,seq_iff]
  constructor
  · rintro ⟨u,h,k⟩
    obtain ⟨p,rfl⟩ := tape_separator.mp (get_bits.mp h)
    exact ⟨p,(put_bits.mp k).symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨encode b,get_bits.mpr rfl,put_bits.mpr rfl⟩

theorem finish_iff : Using (.seq (copying alphabet) rotate) (tape a b) q ↔
    a ⊆ alphabet ∧ q = tape (b ++ a) [] := by
  rw [seq_iff]
  constructor
  · rintro ⟨u,h,k⟩
    obtain ⟨x,y,rfl,s,rfl⟩ := copying_iff.mp h
    obtain ⟨rfl,rfl⟩ := rotate_iff.mp k
    rw [List.append_nil]
    exact ⟨s,rfl⟩
  · rintro ⟨s,rfl⟩
    exact ⟨_,copying_iff.mpr ⟨a,[],(List.append_nil a).symm,s,rfl⟩,
      rotate_iff.mpr ⟨rfl,rfl⟩⟩

theorem phase_iff (ha : a ⊆ alphabet) : Using (phase alphabet R) (tape a []) q ↔
    ∃ b, Step R a b ∧ q = tape b [] := by
  rw [phase,seq_iff]
  constructor
  · rintro ⟨u,h,k⟩
    obtain ⟨x,c,rfl,_,rfl⟩ := copying_iff.mp h
    obtain ⟨v,l,m⟩ := seq_iff.mp k
    obtain ⟨r,s,t⟩ := choose_iff.mp l
    obtain ⟨y,rfl,rfl⟩ := replace_iff.mp t
    exact ⟨_,⟨x,y,r,s,(List.append_assoc _ _ _).symm,rfl⟩,(finish_iff.mp m).2⟩
  · rintro ⟨_,⟨x,y,r,s,rfl,rfl⟩,rfl⟩
    obtain ⟨t,v⟩ := List.append_subset.mp ha
    refine ⟨_,copying_iff.mpr ⟨x,r.1 ++ y,List.append_assoc _ _ _,
      (List.append_subset.mp t).1,rfl⟩,seq_iff.mpr ⟨tape y (x ++ r.2),?_,?_⟩⟩
    · exact choose_iff.mpr ⟨r,s,replace_iff.mpr ⟨y,rfl,rfl⟩⟩
    · exact finish_iff.mpr ⟨v,rfl⟩

end Matching.Adversary.Source
