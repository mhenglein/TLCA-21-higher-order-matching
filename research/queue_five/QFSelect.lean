import QFTable

/-! # Computing the finite choices of templates in a row -/

namespace Matching.Adversary.Five

open Source (Controller)
open Run (Builds Bit Series mapInput)

variable {I J : Type} {s : I → Run.Tree} {t : J → Run.Tree}
variable {c : I → Controller}

abbrev Exams (c : I → Controller) := ∀ i, Exam (Hue (c i).size)
abbrev Rows (c : I → Controller) := ∀ i, Row (c i).size

inductive ExamOK (s : I → Run.Tree) (c : I → Controller) : Exams c → Prop where
  | total : ExamOK s c (fun _ => .total)
  | group (g : Bool) : ExamOK s c (fun _ => .group g)
  | state {x : Places c} (h : Known s x) : ExamOK s c (fun i => .one (.inl (x i)))
  | data (b p : Bool) : ExamOK s c (fun _ => .one (.inr (b,p)))

inductive RowOK (s : I → Run.Tree) (c : I → Controller) : Rows c → Prop where
  | basic (r : Basic) : RowOK s c (fun _ => .inl r)
  | word {a : Exams c} (h : ExamOK s c a) : RowOK s c (fun i => .inr (a i))

variable {r : Rows c} {a : Exams c} {x : Places c}

theorem RowOK.along (h : RowOK s c r) (j : J → I) (q : Builds t (fun z => s (j z))) :
    RowOK t (c ∘ j) (fun z => r (j z)) := by
  cases h with
  | basic b => exact .basic b
  | word k =>
    cases k with
    | total => exact .word .total
    | group g => exact .word (.group g)
    | data b p => exact .word (.data b p)
    | state l => exact .word (.state (l.along j q))

theorem orderBit (h : ExamOK s c a) : Bit s (fun i => (exam isData (a i)).ordered) := by
  cases h with
  | total => exact Bit.fixed _ false
  | group | data | state => exact Bit.fixed _ true

theorem stateBit (h : ExamOK s c a) (p : Known s x) :
    Bit s (fun i => (exam isData (a i)).pick (.inl (x i))) := by
  cases h with
  | total => exact Bit.fixed _ true
  | group g => exact Bit.fixed _ (false == g)
  | data => exact Bit.fixed _ false
  | state k =>
    refine (state_equal p k).congr ?_
    intro i
    simp [exam]

theorem dataBit (h : ExamOK s c a) (p : Known s x) (g b : Bool) :
    Bit s (fun i => (exam isData (a i)).pick (tape ⟨x i,g,b⟩)) := by
  cases h with
  | total => exact Bit.fixed _ true
  | group k => exact Bit.fixed _ (true == k)
  | state => exact Bit.fixed _ false
  | data b' p' =>
    have d := bit_equal (parityKnown p g) (Bit.fixed _ p')
    refine ((Bit.fixed _ (decide (b = b'))).and d).congr ?_
    intro i
    simp [exam,tape]

theorem flags_build {o x y z : I → Bool} (a : Bit s o) (b : Bit s x)
    (d : Bit s y) (e : Bit s z) (f : Kind → Run.Tree) :
    Builds s (fun i => f (.inr ⟨o i,x i,y i,z i⟩)) := by
  apply bit_switch a (fun i v => f (.inr ⟨v,x i,y i,z i⟩))
  intro u
  apply bit_switch b (fun i v => f (.inr ⟨u,v,y i,z i⟩))
  intro l
  apply bit_switch d (fun i v => f (.inr ⟨u,l,v,z i⟩))
  intro w
  apply bit_switch e (fun _ v => f (.inr ⟨u,l,w,v⟩))
  intro j
  exact Builds.const _ _

theorem single_build (h : RowOK s c r) (p : Known s x) (f : Kind → Run.Tree) :
    Builds s (fun i => f (singleFlag (r i) (.inl (x i)))) := by
  cases h with
  | basic z => exact Builds.const _ (f (.inl z))
  | word k =>
    exact flags_build (orderBit k) (stateBit k p) (Bit.fixed _ false) (Bit.fixed _ false) f

theorem move_build (h : RowOK s c r) (tab : Table s c) (p : Known s x) (g b : Bool)
    (f : Kind → Run.Tree) :
    Builds s (fun i => f (moveFlag (c i).machine (r i) ⟨x i,g,b⟩)) := by
  cases h with
  | basic z => exact Builds.const _ (f (.inl z))
  | word k =>
    exact flags_build (orderBit k) (stateBit k p) (stateBit k (destKnown tab p g b))
      (dataBit k p g b) f

theorem row_series (tab : Table s c) (out : ∀ i, Row (c i).size → Run.Tree)
    (fixed : ∀ r : Rows c, RowOK s c r → Builds s (fun i => out i (r i)))
    (vary : Builds (PlaceInput s c) (fun j => out j.1 (.inr (.one (.inl j.2))))) :
    Series s out (fun i => rows (c i).size) := by
  have small (l : List Basic) :
      Series s out (fun _ => l.map Sum.inl) := by
    induction l with
    | nil => exact Builds.const _ .nil
    | cons b l ih => exact (fixed _ (.basic b)).node ih
  have top : Series s out (fun _ => [.inr .total,.inr (.group false),.inr (.group true)]) :=
    (fixed _ (.word .total)).node ((fixed _ (.word (.group false))).node
      ((fixed _ (.word (.group true))).node (Builds.const _ .nil)))
  have col : Series s out
      (fun i => (states (c i).size).map (fun q => .inr (.one (.inl q)))) :=
    (stateSeries tab).map out (fun _ q => .inr (.one (.inl q))) vary
  have last : Series s out (fun i => (dataTests (c i).size).map Sum.inr) := by
    have f := fun b p => fixed _ (.word (.data b p))
    exact (f false false).node ((f false true).node
      ((f true false).node ((f true true).node (Builds.const _ .nil))))
  refine ((small basics).append ((top.append col).append last)).congr ?_
  intro i
  simp only [rows,exams,List.map_append,List.map_map,Function.comp_def]
  rfl

end Matching.Adversary.Five
