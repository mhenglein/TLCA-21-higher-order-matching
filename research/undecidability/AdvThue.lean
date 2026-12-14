import AdvRegular
import AdvBareWitness

/-! # Directed word reachability as a second source problem -/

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

/-! A finite directed string rewriting system. The set of copyable
symbols can be read off the initial word and the right sides of rules.
The goal is checked in full, including the final separator. -/
namespace Matching.Adversary.Source

open Queue (Machine Runs acceptsQueue)
variable {m n : Nat} {X Y : Type}

variable {a b x y z alphabet : Word} {q u v : Bits} {R : Rules}

def symbols (R : Rules) (x : Word) := x ++ R.flatMap Prod.snd

def program (R : Rules) (x y : Word) : Rx :=
  .seq (putBits (tape x [])) (.seq (.star (phase (symbols R x) R)) (getBits (tape y [])))

def Reaches (R : Rules) (x y : Word) := Path (Step R) x y

theorem step_closed (h : Step R a b) (ha : a ⊆ symbols R z) : b ⊆ symbols R z := by
  obtain ⟨l,r,s,k,rfl,rfl⟩ := h
  obtain ⟨u,v⟩ := List.append_subset.mp ha
  refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨(List.append_subset.mp u).1,?_⟩,v⟩
  intro i e
  exact List.mem_append_right z (List.mem_flatMap.mpr ⟨s,k,e⟩)

theorem phase_forward (h : Path (Using (phase (symbols R z) R)) u q) :
    ∀ a, a ⊆ symbols R z → u = tape a [] → ∃ b, Reaches R a b ∧ q = tape b [] := by
  induction h with
  | stop => exact fun a _ e => ⟨a,.stop,e⟩
  | next k _ ih =>
    rintro a ha rfl
    obtain ⟨c,s,rfl⟩ := (phase_iff ha).mp k
    obtain ⟨b,t,e⟩ := ih _ (step_closed s ha) rfl
    exact ⟨b,.next s t,e⟩

theorem phase_backward (h : Path (Step R) a b) (ha : a ⊆ symbols R z) :
    Path (Using (phase (symbols R z) R)) (tape a []) (tape b []) := by
  induction h with
  | stop => exact .stop
  | next s _ ih =>
    exact .next ((phase_iff ha).mpr ⟨_,s,rfl⟩) (ih (step_closed s ha))

theorem reach_iff : Reaches R x y ↔ Using (program R x y) [] [] := by
  have hx : x ⊆ symbols R x := List.subset_append_left _ _
  simp only [program,seq_iff,put_bits,get_bits,List.nil_append,List.append_nil,
    exists_eq_right,star_iff]
  constructor
  · exact fun h => ⟨_,rfl,phase_backward h hx⟩
  · rintro ⟨_,rfl,h⟩
    obtain ⟨b,t,e⟩ := phase_forward h _ hx rfl
    exact (tape_inj.mp e).symm ▸ t

theorem recognizes_iff {P : Controller} (h : Recognizes P (program R x y)) :
    Reaches R x y ↔ acceptsQueue P.machine := reach_iff.trans (controller_iff h).symm

end Matching.Adversary.Source

/-! One executable map from finite directed string rewriting to one
ordinary higher-order βη matching problem. Words use natural numbers
as letters. The finite alphabet is implicit in the input. -/
namespace Matching.Adversary.Source

open Queue (Machine Runs acceptsQueue)
variable {m n : Nat} {X Y : Type}


def controller (R : Rules) (x y : Word) : Controller := compile (program R x y)

def translate (R : Rules) (x y : Word) : Problem :=
  Arena.Code.instanceOf (controller R x y).machine

theorem queue_iff (R : Rules) (x y : Word) :
    Reaches R x y ↔ acceptsQueue (controller R x y).machine :=
  recognizes_iff (correct _)

theorem reduction (R : Rules) (x y : Word) :
    Reaches R x y ↔ Matching.Solvable (translate R x y) :=
  (queue_iff R x y).trans (Arena.Code.reduction _)

theorem open_reduction (R : Rules) (x y : Word) :
    Reaches R x y ↔ Matching.OpenSolvable (translate R x y) :=
  (queue_iff R x y).trans (Arena.Code.open_reduction _)

theorem pure_input (R : Rules) (x y : Word) :
    Arena.Code.PureInput (translate R x y) :=
  Arena.Code.pure_input _

theorem pure_reduction (R : Rules) (x y : Word) :
    Reaches R x y ↔ Arena.Code.PureSolvable (translate R x y) :=
  (queue_iff R x y).trans (Arena.Code.pure_reduction _)

theorem shape (R : Rules) (x y : Word) :
    ∃ t, (translate R x y).unknowns = [t] ∧ t.order = 8 ∧ (translate R x y).result.order = 7 := by
  obtain ⟨h,k,_,l⟩ := Arena.Code.one_unknown (controller R x y).machine
  exact ⟨_,h,k,l⟩

end Matching.Adversary.Source

/-! Rules with empty sides, and a target that uses a symbol the
initial word and all right sides lack. These checks use the uniform
reduction without expanding its large equations. -/
namespace Matching.Adversary.Source

open Queue (Machine Runs acceptsQueue)
variable {m n : Nat} {X Y : Type}


theorem symbols_closed {R : Rules} {x y : Word} (h : Reaches R x y) :
    y ⊆ symbols R x := by
  have aux : ∀ {a b : Word}, Path (Step R) a b → a ⊆ symbols R x → b ⊆ symbols R x := by
    intro a b k
    induction k with
    | stop => exact fun f => f
    | next t _ ih => exact fun f => ih (step_closed t f)
  exact aux h (List.subset_append_left _ _)

theorem empty_sides : Reaches [([],[2]),([1],[])] [0,1] [0,2] := by
  refine .next (y := [0,2,1]) ?_ (.next ?_ .stop)
  · exact ⟨[0],[1],([],[2]),by simp,rfl,rfl⟩
  · exact ⟨[0,2],[],([1],[]),by simp,rfl,rfl⟩

theorem positive :
    Arena.Code.PureSolvable (translate [([],[2]),([1],[])] [0,1] [0,2]) :=
  (pure_reduction _ _ _).mp empty_sides

theorem negative :
    ¬ Matching.OpenSolvable (translate [([],[2]),([1],[])] [0,1] [0,3]) := by
  intro h
  have k := symbols_closed ((open_reduction _ _ _).mpr h)
  have bad := k (show 3 ∈ ([0,3] : Word) by simp)
  simp [symbols] at bad

end Matching.Adversary.Source
