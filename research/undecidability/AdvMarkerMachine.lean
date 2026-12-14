import AdvMarkerFragment
import AdvDirectMachine

/-! # Printing both restrictions

The direct printer already accepts an arbitrary starting level.
For the repeated-call version the register program starts at 0.
Under the single call, f, x, g and y have levels 1 to 4. The
function being tested binds its own input at level 5. -/

namespace Matching.Adversary.Run.Print.DirectPrinter

open Source Run Print
open Arena Arena.Code Probe Arena.Paths
open Trim (C o U)
open Run.Tree (node nil)
variable {I : Type} {s : I → Raw} {c : I → Controller} {T : Ty}

def shell (j : Nat) (t : Ty) (p : Raw) :=
  let q := lam t (app (app p (name 1)) (name 2))
  let v := lam t (app (name 3) (app q (name 4)))
  lam U (lam o (lam (o ⇒ O j) (app (name 0) v)))

theorem raw_shell (j : Nat) (p : Tm [T] C) :
    raw (Marker.sole (Marker.probe j (Marker.focus p))) (env 0) 1 =
      shell j T (raw p (env 5) 6) := by
  simp only [Marker.sole,Marker.probe,Marker.focus,ren,ren_ren,raw]
  erw [ren_ren p,raw_ren p _ _ (env 5)]
  · rfl
  · intro b i
    cases i with
    | vz => rfl
    | vs i => cases i

theorem bShell (j : Nat) {t : I → Ty} {p : I → Raw} (a : Builds s (fun i => ty (t i)))
    (b : Builds s p) : Builds s (fun i => shell j (t i) (p i)) := by
  have q := bLam a (bApp (bApp b (Builds.const _ (name 1))) (Builds.const _ (name 2)))
  have v := bLam a (bApp (Builds.const _ (name 3)) (bApp q (Builds.const _ (name 4))))
  exact bBind U (bBind o (bBind (o ⇒ O j) (bApp (Builds.const _ (name 0)) v)))

theorem print_rows (level : Nat) (h : Control s c) :
    Builds s (fun i => raw (Marker.rows (c i).machine) (env level) (level+1)) :=
  (bCompact (bScript level h)).congr (fun i => (raw_collect level (c i) _).symm)

theorem print_seven (j : Nat) (h : Control s c) :
    Builds s (fun i => encode (Marker.seven j (c i).machine)) := by
  have names := (bGoal (controlWidth h)).node (Builds.const _ nil)
  have l := bApp (Builds.const _ (raw (Marker.showResult (Γ := []) j) (env 0) 1))
    (print_rows 0 h)
  exact names.node ((Builds.const _ (ty (Marker.Result j))).node
    (l.node (Builds.const _ (Print.closed (Marker.target j) 0))))

theorem print_nine (j : Nat) (h : Control s c) :
    Builds s (fun i => encode (Marker.nine j (c i).machine)) := by
  have t := bGoal (controlWidth h)
  have o' := Builds.const s (ty (O j))
  have names := ((t.node o').node o').node (Builds.const _ nil)
  have l := (bShell j t (print_rows 5 h)).congr
    (fun i => (raw_shell j (Marker.rows (c i).machine)).symm)
  exact names.node ((Builds.const _ (ty (Marker.Result j))).node
    (l.node (Builds.const _ (Print.closed (Marker.target j) 0))))

end Matching.Adversary.Run.Print.DirectPrinter

namespace Matching.Adversary.Run.Marked

open Source Marker
open Tape (Machine Stops DecidesAt)

def repeated (j : Nat) : Compiler output (Marker.Restricted j 7) Solvable where
  build c := seven j c.machine
  printer := @outputProgram Controller controllerCode (fun c => seven j c.machine)
    (@Print.DirectPrinter.print_seven Controller controllerCode (fun c => c) j
      (Builds.input controllerCode))
  promise c := seven_shape j c.machine
  correct c := seven_iff j c.machine

def single (j : Nat) : Compiler output (Marker.Single j) Solvable where
  build c := nine j c.machine
  printer := @outputProgram Controller controllerCode (fun c => nine j c.machine)
    (@Print.DirectPrinter.print_nine Controller controllerCode (fun c => c) j
      (Builds.input controllerCode))
  promise c := nine_shape j c.machine
  correct c := nine_iff j c.machine

def pureRepeated (j : Nat) : Compiler output (Marker.Restricted j 7) (PureSolves j 7) where
  build := (repeated j).build
  printer := (repeated j).printer
  promise := (repeated j).promise
  correct c := pure_seven j c.machine

def pureSingle (j : Nat) : Compiler output (Marker.Single j) (PureSolves j 9) where
  build := (single j).build
  printer := (single j).printer
  promise := (single j).promise
  correct c := pure_nine j c.machine

theorem repeated_undecidable (j : Nat) (M : Machine) :
    ¬ ∀ P, Marker.Restricted j 7 P → DecidesAt M (output P) (Solvable P) :=
  (repeated j).undecidable M

theorem reduction (j : Nat) (M : Machine) :
    ∃ F : Bits → Problem, Words (cells truth) (fun w => output (F w)) ∧
      ∀ w, Marker.Single j (F w) ∧ (Stops M w true ↔ Solvable (F w)) :=
  (single j).reduction M

theorem diagonal (j : Nat) (M : Machine) :
    ∃ P, Marker.Single j P ∧ (Stops M (output P) false ↔ Solvable P) :=
  (single j).self M false

theorem undecidable (j : Nat) (M : Machine) :
    ¬ ∀ P, Marker.Single j P → DecidesAt M (output P) (Solvable P) :=
  (single j).undecidable M

theorem pure_undecidable (j : Nat) (M : Machine) :
    ¬ ∀ P, Marker.Single j P → DecidesAt M (output P) (PureSolves j 9 P) :=
  (pureSingle j).undecidable M

theorem open_undecidable (j : Nat) (M : Machine) :
    ¬ ∀ P, Marker.Single j P → DecidesAt M (output P) (OpenSolvable P) := by
  intro h
  apply undecidable j M
  intro P k
  rw [← Matching.open_iff]
  exact h P k

theorem negative_unrecognizable (j : Nat) (M : Machine) :
    ¬ ∀ P, Marker.Single j P → (Stops M (output P) true ↔ ¬ Solvable P) :=
  (single j).negative_unrecognizable M


/-- Both counts refer to the unique free variable at level zero. -/
theorem one_atom_once (M : Machine) :
    ¬ ∀ P, Marker.Single 0 P → calls (code P.lhs) = 1 → calls (nf P.lhs) = 1 →
      DecidesAt M (output P) (Solvable P) :=
  fun h => undecidable 0 M (fun P p => h P p p.count.1 p.count.2)

/-- With both atoms we retain the exact earlier fixed right side and
its type. Only the order of the unknown drops, from eight to seven. -/
theorem original_target (M : Machine) :
    ¬ ∀ P, Marker.Restricted 1 7 P → HEq P.rhs Arena.Code.Pack.answer2 →
      DecidesAt M (output P) (Solvable P) :=
  fun h => repeated_undecidable 1 M (fun P p => h P p p.2.2.2.2.1)

end Matching.Adversary.Run.Marked
