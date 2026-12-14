import AdvDiagonalInput

/-! An ordinary deterministic one-tape machine. State and alphabet
are arbitrary finite sets with distinguished input and halting symbols.
Both sides of the tape extend indefinitely by blanks. -/
namespace Matching.Adversary.Run.Tape

open Source
open Run.Tree
variable {I X Y : Type} {s : I → Tree}

inductive Move where
  | left
  | right
  | stay
  deriving DecidableEq, Repr

structure Machine where
  states : Nat
  alphabet : Nat
  blank : Fin alphabet
  zero : Fin alphabet
  one : Fin alphabet
  start : Fin states
  yes : Fin states
  no : Fin states
  separate : yes ≠ no
  next : Fin states → Fin alphabet → Fin states
  write : Fin states → Fin alphabet → Fin alphabet
  move : Fin states → Fin alphabet → Move

abbrev Letter (M : Machine) := Fin M.alphabet
abbrev State (M : Machine) := Fin M.states

structure Config (M : Machine) where
  state : State M
  left : List (Letter M)
  scan : Letter M
  right : List (Letter M)

def input (M : Machine) (b : Bool) : Letter M := if b then M.one else M.zero

def initial (M : Machine) (w : Source.Bits) : Config M :=
  let v := w.map (input M)
  ⟨M.start,[],v.headD M.blank,v.tail⟩

def final (M : Machine) (b : Bool) : State M := if b then M.yes else M.no

variable {M : Machine}

def halted (q : Config M) : Bool :=
  decide (q.state = M.yes) || decide (q.state = M.no)

def shift (q : Config M) (r : State M) (a : Letter M) : Move → Config M
  | .left => ⟨r,q.left.tail,q.left.headD M.blank,a :: q.right⟩
  | .right => ⟨r,a :: q.left,q.right.headD M.blank,q.right.tail⟩
  | .stay => ⟨r,q.left,a,q.right⟩

def advance (q : Config M) : Config M :=
  if halted q then q else
    shift q (M.next q.state q.scan) (M.write q.state q.scan) (M.move q.state q.scan)

def Reach (q t : Config M) := Path (fun (x y : Config M) => y = advance x) q t

def Stops (M : Machine) (w : Source.Bits) (b : Bool) :=
  ∃ t, Reach (initial M w) t ∧ t.state = final M b

def DecidesAt (M : Machine) (w : Source.Bits) (P : Prop) :=
  ∃ b : Bool, Stops M w b ∧ (b = true ↔ P)

theorem final_halted {q : Config M} {b} (a : q.state = final M b) : halted q = true := by
  cases b <;> simp [halted,a,final]

theorem stable {q t : Config M} (h : Reach q t) (p : halted q = true) : q = t := by
  induction h with
  | stop => rfl
  | @next x y _ a _ ih =>
    have e : y = x := a.trans (by simp [advance,p])
    rw [e] at ih
    exact ih p

theorem unique {q r t : Config M} (h : Reach q r) (k : Reach q t)
    (a : halted r = true) (b : halted t = true) : r = t := by
  induction h generalizing t with
  | stop => exact stable k a
  | @next x y r p e ih =>
    cases k with
    | stop => exact (stable (.next p e) b).symm
    | @next _ v _ u f =>
      have eq : v = y := u.trans p.symm
      rw [eq] at f
      exact ih f a b

theorem unique_stop {w : Source.Bits} {a b} (h : Stops M w a) (k : Stops M w b) : a = b := by
  obtain ⟨q,u,a'⟩ := h
  obtain ⟨t,v,b'⟩ := k
  have e := unique u v (final_halted a') (final_halted b')
  subst t
  have d := a'.symm.trans b'
  cases a <;> cases b <;> simp [final,M.separate,Ne.symm M.separate] at *

theorem rejects_iff {w : Source.Bits} {P : Prop} (h : DecidesAt M w P) :
    Stops M w false ↔ ¬ P := by
  obtain ⟨b,k,a⟩ := h
  constructor
  · exact fun r p => Bool.false_ne_true ((unique_stop r k).trans (a.mpr p))
  · intro r
    cases b
    · exact k
    · exact False.elim (r (a.mp rfl))

end Matching.Adversary.Run.Tape
