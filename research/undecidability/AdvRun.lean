import AdvSourcePath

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
