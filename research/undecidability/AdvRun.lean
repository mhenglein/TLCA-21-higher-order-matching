import AdvQueueMachine

/-! # From finite controllers to programs on binary trees -/

/-! Regular expressions over the four queue instructions. Acceptance
by an expression and feasibility on a queue are separate conditions. -/
namespace Matching.Adversary.Source

open Queue (Machine Runs acceptsQueue)
variable {m n : Nat} {X Y : Type}

inductive Action where
  | put (x : Bool)
  | get (x : Bool)
  deriving DecidableEq, Repr

abbrev Log := List Action

inductive Many (p : Log → Prop) : Log → Prop where
  | nil : Many p []
  | cons {x y} : p x → Many p y → Many p (x ++ y)

inductive Rx where
  | fail
  | unit
  | letter (a : Action)
  | plus (p q : Rx)
  | seq (p q : Rx)
  | star (p : Rx)
  deriving DecidableEq, Repr

def matchesLog : Rx → Log → Prop
  | .fail, _ => False
  | .unit, w => w = []
  | .letter a, w => w = [a]
  | .plus p q, w => matchesLog p w ∨ matchesLog q w
  | .seq p q, w => ∃ x y, w = x ++ y ∧ matchesLog p x ∧ matchesLog q y
  | .star p, w => Many (matchesLog p) w

def transit (M : Machine m) (s : Fin m) : Action → Fin m
  | .put b => M.put s b
  | .get b => M.get s b

def drive (M : Machine m) : Fin m → Log → Fin m
  | s, [] => s
  | s, a :: l => drive M (transit M s a) l

def accepts (M : Machine m) (w : Log) := M.final (drive M M.start w) = true

structure Controller where
  size : Nat
  machine : Machine size

def Recognizes (P : Controller) (p : Rx) := ∀ w, accepts P.machine w ↔ matchesLog p w

end Matching.Adversary.Source

/-! Interleaving regular control with one FIFO bit queue. The regular
language of the control accepts precisely the permitted action logs. -/
namespace Matching.Adversary.Source

open Queue (Machine Runs acceptsQueue)
variable {m n : Nat} {X Y : Type}

abbrev Bits := List Bool

def replay : Log → Bits → Option Bits
  | [], q => some q
  | .put b :: w, q => replay w (q ++ [b])
  | .get _ :: _, [] => none
  | .get b :: w, a :: q => if b = a then replay w q else none

def Using (p : Rx) (q v : Bits) := ∃ w, matchesLog p w ∧ replay w q = some v

theorem replay_append (x y : Log) (q : Bits) :
    replay (x ++ y) q = (replay x q).bind (replay y) := by
  induction x generalizing q with
  | nil => rfl
  | cons a x h =>
    cases a with
    | put b => exact h (q ++ [b])
    | get b =>
      cases q with
      | nil => rfl
      | cons c q =>
        by_cases k : b = c <;> simp [replay,k,h]

theorem replay_split (x y : Log) (q v : Bits) :
    replay (x ++ y) q = some v ↔ ∃ u, replay x q = some u ∧ replay y u = some v := by
  rw [replay_append]
  cases replay x q <;> simp

theorem runs_log (M : Machine m) (s) (q) :
    Runs M s q ↔ ∃ w, M.final (drive M s w) = true ∧ replay w q = some [] := by
  constructor
  · intro k
    induction k with
    | stop h => exact ⟨[],h,rfl⟩
    | put b _ h =>
      obtain ⟨w,p,u⟩ := h
      exact ⟨.put b :: w,p,u⟩
    | @get s q b _ h =>
      obtain ⟨w,p,u⟩ := h
      exact ⟨.get b :: w,p,by simp [replay,u]⟩
  · rintro ⟨w,h,k⟩
    induction w generalizing q s with
    | nil =>
      have e : q = [] := Option.some.inj k
      subst q
      exact .stop h
    | cons a w ih =>
      cases a with
      | put b => exact .put b (ih _ _ h k)
      | get b =>
        cases q with
        | nil => cases k
        | cons c q =>
          rw [replay] at k
          split at k
          · next e =>
            subst c
            exact .get (ih _ _ h k)
          · cases k

theorem controller_iff {P : Controller} {p : Rx} (h : Recognizes P p) :
    acceptsQueue P.machine ↔ Using p [] [] := by
  rw [acceptsQueue,runs_log,Using]
  exact exists_congr fun w => and_congr (h w) Iff.rfl

theorem seq_iff {p r : Rx} {q v} :
    Using (.seq p r) q v ↔ ∃ u, Using p q u ∧ Using r u v := by
  constructor
  · rintro ⟨w,⟨x,y,rfl,a,b⟩,h⟩
    obtain ⟨u,c,d⟩ := (replay_split _ _ _ _).mp h
    exact ⟨u,⟨x,a,c⟩,y,b,d⟩
  · rintro ⟨u,⟨x,a,c⟩,y,b,d⟩
    exact ⟨x++y,⟨x,y,rfl,a,b⟩,(replay_split _ _ _ _).mpr ⟨u,c,d⟩⟩

theorem plus_iff {p r : Rx} {q v} :
    Using (.plus p r) q v ↔ Using p q v ∨ Using r q v := by
  constructor
  · rintro ⟨w,a|b,h⟩
    · exact Or.inl ⟨w,a,h⟩
    · exact Or.inr ⟨w,b,h⟩
  · rintro (⟨w,a,h⟩|⟨w,b,h⟩)
    · exact ⟨w,Or.inl a,h⟩
    · exact ⟨w,Or.inr b,h⟩

end Matching.Adversary.Source

/-! Concatenation, finite choice and iteration of log fragments. -/
namespace Matching.Adversary.Source

open Queue (Machine Runs acceptsQueue)
variable {m n : Nat} {X Y : Type}

inductive Path (r : X → X → Prop) : X → X → Prop where
  | stop {x} : Path r x x
  | next {x y z} : r x y → Path r y z → Path r x z

variable {p : Rx} {q u v : Bits}

theorem star_iff : Using (.star p) q v ↔ Path (Using p) q v := by
  constructor
  · rintro ⟨w,h,k⟩
    change Many (matchesLog p) w at h
    induction h generalizing q with
    | nil =>
      cases Option.some.inj k
      exact .stop
    | cons a _ ih =>
      obtain ⟨t,b,c⟩ := (replay_split _ _ _ _).mp k
      exact .next ⟨_,a,b⟩ (ih c)
  · intro h
    induction h with
    | stop => exact ⟨[],Many.nil,rfl⟩
    | next k _ ih =>
      obtain ⟨x,a,b⟩ := k
      obtain ⟨y,c,d⟩ := ih
      exact ⟨x++y,Many.cons a c,(replay_split _ _ _ _).mpr ⟨_,b,d⟩⟩

def choose (f : X → Rx) : List X → Rx
  | [] => .fail
  | x :: l => .plus (f x) (choose f l)

theorem choose_iff {f : X → Rx} {l} : Using (choose f l) q v ↔ ∃ x ∈ l, Using (f x) q v := by
  induction l with
  | nil =>
    exact ⟨fun ⟨_,k,_⟩ => False.elim k,fun ⟨_,k,_⟩ => nomatch k⟩
  | cons x l ih =>
    rw [choose,plus_iff,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

def spell : Log → Rx
  | [] => .unit
  | a :: w => .seq (.letter a) (spell w)

theorem spell_match (x y : Log) : matchesLog (spell x) y ↔ y = x := by
  induction x generalizing y with
  | nil => exact Iff.rfl
  | cons a x h =>
    simp only [spell,matchesLog,h]
    constructor
    · rintro ⟨_,_,rfl,rfl,rfl⟩
      rfl
    · rintro rfl
      exact ⟨[a],x,rfl,rfl,rfl⟩

theorem spell_iff {w} : Using (spell w) q v ↔ replay w q = some v := by
  simp [Using,spell_match]

def putBits (x : Bits) := spell (x.map Action.put)
def getBits (x : Bits) := spell (x.map Action.get)

theorem put_bits {x} : Using (putBits x) q v ↔ q ++ x = v := by
  rw [putBits,spell_iff]
  induction x generalizing q with
  | nil => simp [replay]
  | cons b x h =>
    rw [List.map_cons,replay,h,List.append_assoc]
    rfl

theorem get_bits {x} : Using (getBits x) q v ↔ q = x ++ v := by
  rw [getBits,spell_iff]
  induction x generalizing q with
  | nil => simp [replay]
  | cons b x h =>
    cases q with
    | nil => simp [replay]
    | cons c q =>
      by_cases a : b = c
      · subst c
        simp [replay,h]
      · simp [replay,a,Ne.symm a]

end Matching.Adversary.Source

/-! A concrete language of finite tree programs. Choice and iteration
are relational. There are no oracles or function-valued instructions.
The same operations on several binary FIFO queues form an intermediate
machine language. -/
namespace Matching.Adversary.Run

open Source
variable {I J X Y : Type}

inductive Tree where
  | nil
  | node (left right : Tree)
  deriving DecidableEq, Repr

inductive Prog where
  | id
  | erase
  | fst
  | snd
  | isNil
  | isNode
  | pair (p q : Prog)
  | seq (p q : Prog)
  | alt (p q : Prog)
  | star (p : Prog)
  deriving Repr

def Eval : Prog → Tree → Tree → Prop
  | .id, x, y => y = x
  | .erase, _, y => y = .nil
  | .fst, x, y => ∃ z, x = .node y z
  | .snd, x, y => ∃ z, x = .node z y
  | .isNil, x, y => x = .nil ∧ y = x
  | .isNode, x, y => (∃ u v, x = .node u v) ∧ y = x
  | .pair p q, x, y => ∃ u v, Eval p x u ∧ Eval q x v ∧ y = .node u v
  | .seq p q, x, y => ∃ z, Eval p x z ∧ Eval q z y
  | .alt p q, x, y => Eval p x y ∨ Eval q x y
  | .star p, x, y => Path (Eval p) x y

def escape : Bits → Bits
  | [] => []
  | b :: x => true :: b :: escape x

def frame (x : Bits) : Bits := escape x ++ [false]

def bits : Tree → Bits
  | .nil => []
  | .node u v => frame (bits u) ++ escape (bits v)

abbrev Store := Nat → Bits

def set (s : Store) (i : Nat) (x : Bits) : Store :=
  fun j => if j = i then x else s j

def blank : Store := fun _ => []
def single (x : Bits) : Store := set blank 0 x

inductive Multi where
  | skip
  | put (i : Nat) (b : Bool)
  | get (i : Nat) (b : Bool)
  | empty (i : Nat)
  | seq (p q : Multi)
  | alt (p q : Multi)
  | star (p : Multi)
  deriving Repr

def Exec : Multi → Store → Store → Prop
  | .skip, s, t => t = s
  | .put i b, s, t => t = set s i (s i ++ [b])
  | .get i b, s, t => ∃ x, s i = b :: x ∧ t = set s i x
  | .empty i, s, t => s i = [] ∧ t = s
  | .seq p q, s, t => ∃ u, Exec p s u ∧ Exec q u t
  | .alt p q, s, t => Exec p s t ∨ Exec q s t
  | .star p, s, t => Path (Exec p) s t

end Matching.Adversary.Run
