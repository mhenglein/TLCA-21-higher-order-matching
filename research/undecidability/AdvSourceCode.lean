import AdvSourcePath

/-! A self-delimiting binary code. The separator is the one-bit word
0, and symbol n has n+1 ones followed by 0. Each complete code word
uses only a finite sequence of the machine's individual bit actions. -/
namespace Matching.Adversary.Source

open Queue (Machine Runs acceptsQueue)
variable {m n : Nat} {X Y : Type}

abbrev Word := List Nat
abbrev Rule := Word × Word
abbrev Rules := List Rule

def block : Nat → Bits
  | 0 => [false]
  | n+1 => true :: block n

def encode : Word → Bits
  | [] => []
  | i :: w => block (i+1) ++ encode w

def tape (a b : Word) : Bits := encode a ++ false :: encode b

theorem block_prefix {u v : Bits} (h : block m ++ u = block n ++ v) : m = n ∧ u = v := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨rfl,(List.cons.inj h).2⟩
    | succ => cases h
  | succ m ih =>
    cases n with
    | zero => cases h
    | succ n =>
      obtain ⟨k,e⟩ := ih (n := n) (List.cons.inj h).2
      exact ⟨congrArg Nat.succ k,e⟩

theorem encode_append (a b : Word) : encode (a ++ b) = encode a ++ encode b := by
  induction a with
  | nil => rfl
  | cons _ _ h => rw [List.cons_append,encode,encode,h,List.append_assoc]

theorem tape_append (a b c : Word) :
    tape (a ++ b) c = encode a ++ tape b c := by
  rw [tape,encode_append,List.append_assoc,tape]

theorem tape_put (a b c : Word) : tape a b ++ encode c = tape a (b ++ c) := by
  simp only [tape,List.append_assoc,List.cons_append,encode_append]

theorem tape_cons (i : Nat) (a b : Word) :
    tape (i :: a) b = block (i+1) ++ tape a b := by
  rw [tape,encode,List.append_assoc,tape]

theorem tape_prefix {a b x : Word} {v : Bits} :
    tape a b = encode x ++ v ↔ ∃ y, a = x ++ y ∧ v = tape y b := by
  constructor
  · intro e
    induction x generalizing a with
    | nil => exact ⟨_,rfl,e.symm⟩
    | cons i x ih =>
      cases a with
      | nil => cases e
      | cons j a =>
        rw [tape_cons,encode,List.append_assoc] at e
        obtain ⟨k,l⟩ := block_prefix e
        obtain ⟨y,q,r⟩ := ih l
        exact ⟨y,by rw [Nat.succ.inj k,q]; rfl,r⟩
  · rintro ⟨y,rfl,rfl⟩
    exact tape_append _ _ _

theorem tape_separator {a b : Word} {v : Bits} :
    tape a b = false :: v ↔ a = [] ∧ v = encode b := by
  cases a with
  | nil => exact ⟨fun e => ⟨rfl,(List.cons.inj e).2.symm⟩,fun h => h.2.symm ▸ rfl⟩
  | cons => exact ⟨(fun e => nomatch e),fun h => nomatch h.1⟩

theorem tape_inj {a b : Word} : tape a [] = tape b [] ↔ a = b := by
  constructor
  · intro e
    obtain ⟨y,k,l⟩ := (tape_prefix (x := b) (v := [false])).mp e
    have p := (tape_separator.mp l.symm).1
    simpa [p] using k
  · exact fun h => h ▸ rfl

end Matching.Adversary.Source
