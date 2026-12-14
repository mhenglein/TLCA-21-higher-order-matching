import ScanMachine
import Whole

namespace Matching.Scan.Track

open HOM.Extraction (Sem SEnv Body stateS allocS readerS fieldS pinS slotIndices outerSummary evalS)
open Live (width refs narrow)
variable {L : Type} {Γ : Ctx} {a : Ty} {b : GT} {k n i : Nat} {T : List (Option Nat)}

/-- Count distinct referenced sites with label below n. -/
def AtMost (k n : Nat) (xs : List Nat) :=
  ∀ ys : List Nat, ys.Nodup → ys ⊆ xs → (∀ i ∈ ys, i < n) → ys.length ≤ k

def Pass (k : Nat) (T : List (Option Nat)) (f : Sem L .o) :=
  ∀ n : Nat, (∀ i ∈ slotIndices (f n), i < n → some i ∈ T) ∧
    AtMost k (n + (outerSummary (f n)).1.length) (outerSummary (f n)).2

def Charged (k : Nat) (T : List (Option Nat)) (f : Sem L .o) :=
  Pass k T f ∧ ∀ n, AtMost k n (slotIndices (f n))

theorem no_sites (k n : Nat) : AtMost k n [] := by
  intro ys _ h _
  cases ys with
  | nil => exact Nat.zero_le _
  | cons => exact False.elim (List.not_mem_nil (h List.mem_cons_self))

theorem charge {f : Sem L .o} {U : List (Option Nat)}
    (p : Pass k T f) (l : T.length ≤ k) (s : T ⊆ U) : Charged k U f := by
  refine ⟨fun n => ⟨fun i h u => s ((p n).1 i h u),(p n).2⟩,?_⟩
  intro n ys d j r
  have m : ys.map some ⊆ T := by
    intro i h
    obtain ⟨v,e,rfl⟩ := List.mem_map.mp h
    exact (p n).1 v (j e) (r v e)
  have q' : (ys.map some).Nodup := d.map some (fun _ _ z e => z (Option.some.inj e))
  have q := q'.length_le_of_subset m
  rw [List.length_map] at q
  exact Nat.le_trans q l

/-- Fresh function labels are introduced exactly at field binders.
The four fields of one physical site may share the same label. -/
inductive Role (L : Type) : (b : GT) → Sem L b → Option Nat → Prop
  | pin (n : Nat) (j : HOM.Branch) : Role L .o (pinS n j) none
  | state (n : Option Nat) : Role L HOM.D (stateS n) none
  | alloc (l : L) : Role L HOM.A (allocS l) none
  | reader : Role L HOM.R readerS none
  | field (n : Nat) (w : HOM.Channel) : Role L HOM.U (fieldS n w) (some n)

def Operand (k : Nat) (L : Type) :
    (b : GT) → List (Option Nat) → Sem L b → Prop
  | .o,T,f => Charged k T f
  | .arr a b,T,f => ∀ (x : Sem L a) (j : Option Nat), Role L a x j →
      Operand k L b (j :: T) (f x)

def HeadOK (k : Nat) (L : Type) (T : List (Option Nat)) : (b : GT) → Sem L b → Prop
  | .o,f => Pass k T f
  | .arr a b,f => ∀ x, Operand k L a T x → HeadOK k L T b (f x)

end Matching.Scan.Track
