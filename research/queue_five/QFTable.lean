import AdvLoad
import QFBounds

/-! # Programs that enumerate the actual port table

A single finite tree program works uniformly in the controller.
A state has a code for the original state and two parity bits.
We use the controller code of AdvLoad, without any additional
information about accepting runs.
-/

namespace Matching.Adversary.Five

open Source (Controller)
open Run (Builds Bit Num Series truth cells num controllerCode entry mapInput)
open Run.Tree (node nil)

variable {m : Nat} {I J : Type} {s : I → Run.Tree} {t : J → Run.Tree}
variable {c : I → Controller}

abbrev Table (s : I → Run.Tree) (c : I → Controller) := Builds s (fun i => controllerCode (c i))

def stateCode (x : State m) : Run.Tree := node (num x.q.val) (node (truth x.put) (truth x.get))

abbrev Places (c : I → Controller) := ∀ i, State (c i).size
abbrev Known (s : I → Run.Tree) {c : I → Controller} (x : Places c) :=
  Builds s (fun i => stateCode (x i))

theorem bit_switch {b : I → Bool} (h : Bit s b) (f : I → Bool → Run.Tree)
    (k : ∀ x, Builds s (fun i => f i x)) : Builds s (fun i => f i (b i)) := by
  refine (h.cond (k true) (k false)).congr ?_
  intro i
  cases b i <;> rfl

theorem bit_equal {a b : I → Bool} (x : Bit s a) (y : Bit s b) :
    Bit s (fun i => decide (a i = b i)) := by
  refine (x.cond y y.neg).congr ?_
  intro i
  dsimp only
  cases a i <;> cases b i <;> rfl

theorem state_equal {x y : Places c} (h : Known s x) (k : Known s y) :
    Bit s (fun i => decide (x i = y i)) := by
  have q := Num.eq (n := fun i => (x i).q.val) (m := fun i => (y i).q.val) h.left k.left
  have p := bit_equal (a := fun i => (x i).put) (b := fun i => (y i).put)
    h.right.left k.right.left
  have r := bit_equal (a := fun i => (x i).get) (b := fun i => (y i).get)
    h.right.right k.right.right
  refine (q.and (p.and r)).congr ?_
  intro i
  dsimp only
  cases x i
  cases y i
  simp [Fin.ext_iff]

theorem tableEntry (h : Table s c) (x : Places c) (p : Known s x) :
    Builds s (fun i => entry (c i) (x i).q) := by
  have u : Series s (fun i => entry (c i)) (fun i => List.finRange (c i).size) := h.right.right
  exact u.select (fun i => (x i).q) p.left

theorem stateSeries (h : Table s c) :
    Series s (fun i => @stateCode (c i).size) (fun i => states (c i).size) := by
  have n : Num s (fun i => (c i).size) := h.left
  apply n.finRange.flatMap
  let input := mapInput s (fun i (x : Fin (c i).size) => num x.val)
  have q : Num input (fun j => j.2.val) := (Builds.input input).right
  have make (p r : Bool) : Builds input
      (fun j => stateCode (State.mk j.2 p r)) :=
    q.node ((Bit.fixed _ p).node (Bit.fixed _ r))
  exact (make false false).node ((make false true).node
    ((make true false).node ((make true true).node (Builds.const _ nil))))

theorem startKnown (h : Table s c) : Known s (c := c) (fun i => start (c i).machine) :=
  h.right.left.node ((Bit.fixed _ false).node (Bit.fixed _ false))

theorem destKnown {x : Places c} (h : Table s c) (p : Known s x) (g b : Bool) :
    Known s (c := c) (fun i => dest (c i).machine ⟨x i,g,b⟩) := by
  have a : Bit s (fun i => (x i).put) := p.right.left
  have d : Bit s (fun i => (x i).get) := p.right.right
  have row := tableEntry h x p
  cases g <;> cases b
  · exact row.right.left.node (a.neg.node d)
  · exact row.right.right.left.node (a.neg.node d)
  · exact row.right.right.right.left.node (a.node d.neg)
  · exact row.right.right.right.right.node (a.node d.neg)

theorem parityKnown {x : Places c} (p : Known s x) (g : Bool) :
    Bit s (fun i => if g then (x i).get else (x i).put) := by
  cases g
  · exact p.right.left
  · exact p.right.right

abbrev PlaceInput (s : I → Run.Tree) (c : I → Controller) :=
  mapInput s (fun i => @stateCode (c i).size)

abbrev Position (c : I → Controller) := Σ i, State (c i).size

def edge (M : Queue.Machine m) (x : State m) (g b : Bool) : Token M :=
  if g then .get ⟨x,g,b⟩ else .put ⟨x,g,b⟩

theorem port_series (h : Table s c) (out : ∀ i, Token (c i).machine → Run.Tree)
    (stop : ∀ i, State (c i).size → Run.Tree)
    (matchStop : ∀ i (e : End (c i).machine), out i (.stop e) = stop i e.val)
    (step : ∀ g b, Builds (PlaceInput s c)
      (fun j => out j.1 (edge (c j.1).machine j.2 g b)))
    (last : Builds (PlaceInput s c) (fun j => stop j.1 j.2)) :
    Series s out (fun i => ports (c i).machine) := by
  have allStates := stateSeries h
  apply Series.append
  · apply allStates.flatMap
    exact (step false false).node ((step false true).node
      ((step true false).node ((step true true).node (Builds.const _ nil))))
  · apply allStates.flatMap
    have v := Builds.input (PlaceInput s c)
    let idx := fun j : Position c => j.1
    have loc : Known (PlaceInput s c) (c := c ∘ idx) (fun j => j.2) := v.right
    have test : Bit (PlaceInput s c) (fun j => (c j.1).machine.final j.2.q) :=
      (tableEntry (c := c ∘ idx) (h.along idx v.left) _ loc).left
    refine (test.cond (last.node (Builds.const _ nil)) (Builds.const _ nil)).congr ?_
    intro j
    dsimp only
    by_cases e : (c j.1).machine.final j.2.q = true
    · simp only [e,↓reduceIte,stops,↓reduceDIte,cells,matchStop]
    · rw [ite_eq_right e,stops,dite_eq_right e]; rfl

end Matching.Adversary.Five
