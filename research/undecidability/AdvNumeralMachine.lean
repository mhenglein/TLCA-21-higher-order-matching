import AdvNumeral
import AdvMarkerMachine

/-! # One head call, one atom, and any fixed Church numeral at least four

Keep the direct queue program as the body. The wrapper takes the
unknown from order seven to nine. All its subterms respect the bound,
and the unique call survives long normalization. -/

namespace Matching.Adversary.Numeral

open Marker (Ask Subject rows calls Bound)
open Trim (o U C)
open Powers (numeral)
open Fragment (All)
open Arena Arena.Paths Arena.Code
variable {Γ : Ctx} {T : Ty} {m r : Nat}

theorem protect_ok : All (Bound 0 9) (protect (Γ := Γ)) := by
  have s : Direct.Simple (protect (Γ := [])) :=
    ⟨Direct.small_C,Direct.small_U,Direct.small_o,
      ⟨True.intro,Direct.small_o,⟨True.intro,True.intro⟩,True.intro⟩,
      True.intro,True.intro⟩
  exact Fragment.map (Direct.every s (fun i => nomatch i))
    (fun p => Marker.widen p (by decide)) keep

theorem word_ok {x : Tm Γ o} {f : Tm Γ U} (h : All (Bound 0 9) f) (k : All (Bound 0 9) x)
    (r : Nat) : All (Bound 0 9) (Powers.word f x r) := by
  induction r with
  | zero => exact k
  | succ _ ih => exact Marker.apply_term h ih

theorem arg_ok {p : Tm [T] C} (a : Direct.Every p) (t : Pure T) (h : T.order = 7) (r : Nat) :
    All (Bound 0 9) (argument r p) := by
  have u := Marker.unary (j := 0) (n := 9) (by decide)
  have z := Marker.atom0 (j := 0) (n := 9) (by decide)
  refine ⟨Marker.ask_bound 0 t h,word_ok ?_ (Marker.apply_term
    (Marker.apply_term (Marker.apply_term protect_ok ?_) ?_) ?_) r⟩
  · exact u
  · exact Fragment.map a (fun b => Marker.widen b (by decide)) _
  · exact u
  · exact z

theorem outer_ok {v : Tm [o,U] (Ask 0 T)} (a : All (Bound 0 9) v) (t : Pure T)
    (h : T.order = 7) : All (Bound 0 9) (outer v) := by
  have u := Marker.unary (j := 0) (n := 9) (by decide)
  have z := Marker.atom0 (j := 0) (n := 9) (by decide)
  have c := Marker.widen (j := 0) (Direct.wide Direct.small_C) (by decide : 7 ≤ 9)
  exact ⟨c,u,z,Marker.subject_bound 0 t h,Marker.rename_term a _⟩

theorem single (v : Tm [o,U] (Ask 0 T)) :
    calls (code (outer v)) = 1 ∧ calls (nf (outer v)) = 1 := by
  let ρ : Ren [o,U] [o,U,Subject 0 T] := fun i => rlift (rlift shift) i
  have k : ∀ {a} (x : Var [o,U] a), 0 < (ρ x).level := by
    intro a x
    cases x with
    | vz => exact Nat.succ_pos _
    | vs x => cases x with
      | vz => exact Nat.succ_pos _
      | vs x => cases x
  unfold outer
  erw [Marker.nf_lam,Marker.nf_lam]
  change 1 + calls (code (ren ρ v)) = 1 ∧ 1 + calls (nf (ren ρ v)) = 1
  rw [Marker.before v ρ k (Nat.succ_pos _),Marker.after_readback v ρ k (Nat.succ_pos _)]
  exact ⟨rfl,rfl⟩

def Restricted (n : Nat) (P : Problem) :=
  P.alphabet = [] ∧ (∃ a, P.unknowns = [a] ∧ Pure a ∧ a.order = 9) ∧
  P.result = C ∧ HEq P.rhs (numeral (Γ := []) n) ∧
  All (Bound 0 9) P.lhs ∧ All (Bound 0 9) P.rhs ∧
  calls (code P.lhs) = 1 ∧ calls (nf P.lhs) = 1

def fixed (r : Nat) (M : Queue.Machine m) := instanceAt r 2 (rows M)

theorem shape (r : Nat) (M : Queue.Machine m) : Restricted (r+2) (fixed r M) := by
  have t := (Direct.fits_goal (m+9)).1
  have h := Direct.goal_order (m+8)
  have left := outer_ok (arg_ok (Marker.rows_ok M) t h r) t h
  have right : All (Bound 0 9) (numeral (Γ := []) (r+2)) := Fragment.weaken
    (Direct.every (Direct.simple_numeral _) (fun i => nomatch i)) (fun p => Marker.widen p (by decide))
  refine ⟨?_,⟨_,rfl,Marker.one_atom (Marker.subject_bound 0 t h).1,
    Marker.subject_order h⟩,rfl,HEq.rfl,left,right,single _⟩
  change symbols (outer (argument r (rows M))) ++ symbols (numeral (Γ := []) (r+2)) = []
  rw [Fragment.symbols_nil left,Fragment.symbols_nil right]
  rfl

theorem reduction (h : 2 ≤ r) (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ Solvable (fixed r M) :=
  (Direct.reduction M).trans (one_number (rows M) (by decide) h).symm


theorem pure_reduction (h : 2 ≤ r) (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ Marker.PureSolves 0 9 (fixed r M) := by
  constructor
  · intro a
    obtain ⟨p,u⟩ := (board_iff M).mp a
    let t := Direct.witness (m+9) p
    have c : Conv (Marker.plug t (rows M)) (numeral 2) :=
      Direct.solves (board M) (canonical (m+6)) p u
    refine ⟨push (Marker.choose 0 t) empty,choose _ _ (by decide) c,?_⟩
    intro b i
    change Var [Subject 0 (Direct.Goal (m+9))] b at i
    cases i with
    | vz =>
      exact Marker.choose_ok 0 (Direct.every (Direct.simple_witness (m+9) p) (fun i => nomatch i))
        (Direct.fits_goal _).1 (Direct.goal_order (m+8))
    | vs i => cases i
  · rintro ⟨σ,v,_⟩
    exact (reduction h M).mpr ⟨σ,v⟩

end Matching.Adversary.Numeral

/- Level 0 is z. Levels 1, 2 and 3 are f, x and y. The old row printer
can start at any level, so its instructions remain unchanged. -/
namespace Matching.Adversary.Run.Print.DirectPrinter

open Source Run Print Numeral
open Trim (C o U)
open Run.Tree (node nil)
variable {I : Type} {s : I → Raw} {c : I → Controller} {T : Ty}

def steps (f x : Raw) : Nat → Raw
  | 0 => x
  | n+1 => app f (steps f x n)

theorem raw_steps {Γ : Ctx} (f : Tm Γ U) (x : Tm Γ o) (e : Names Γ) (l r : Nat) :
    raw (Powers.word f x r) e l = steps (raw f e l) (raw x e l) r := by
  induction r with
  | zero => rfl
  | succ _ ih => exact congrArg (app (raw f e l)) ih

def surround (r : Nat) (t : Ty) (p : Raw) :=
  let v := app (app (app (Print.closed protect 4) p) (name 1)) (name 2)
  lam U (lam o (app (name 0) (lam t (steps (name 1) v r))))

theorem raw_surround (r : Nat) (p : Tm [T] C) :
    raw (outer (argument r p)) (env 0) 1 = surround r T (raw p (env 3) 4) := by
  let d := @add [U] o (name 2) (env 1)
  have e : ∀ {a} (i : Var [o,U] a),
      add (name 2) (add (name 1) (env (Γ := [Marker.Subject 0 T]) 0))
        (rlift (rlift shift) i) = d i := by
    intro _ i
    cases i with
    | vz => rfl
    | vs i => cases i with
      | vz => rfl
      | vs i => cases i
  simp only [outer,raw]
  erw [raw_ren (argument r p) _ _ d e]
  unfold argument
  erw [raw,raw_steps]
  simp only [raw]
  erw [raw_ren p _ _ (env 3)]
  · rfl
  · intro _ i
    cases i with
    | vz => rfl
    | vs i => cases i

theorem bSteps {v : I → Raw} (h : Builds s v) (r : Nat) :
    Builds s (fun i => steps (name 1) (v i) r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact bApp (Builds.const _ (name 1)) ih

theorem bSurround (r : Nat) {t : I → Ty} {p : I → Raw} (a : Builds s (fun i => ty (t i)))
    (b : Builds s p) : Builds s (fun i => surround r (t i) (p i)) := by
  have v := bApp (bApp (bApp (Builds.const s (Print.closed protect 4)) b)
    (Builds.const _ (name 1))) (Builds.const _ (name 2))
  exact bBind U (bBind o (bApp (Builds.const _ (name 0)) (bLam a (bSteps v r))))

theorem print_number (r : Nat) (h : Control s c) :
    Builds s (fun i => encode (Numeral.fixed r (c i).machine)) := by
  have t := bGoal (controlWidth h)
  have a := Builds.const s (ty o)
  have names := ((t.node a).node a).node (Builds.const _ nil)
  have l := (bSurround r t (print_rows 3 h)).congr
    (fun i => (raw_surround r (Marker.rows (c i).machine)).symm)
  exact names.node ((Builds.const _ (ty C)).node
    (l.node (Builds.const _ (Print.closed (Powers.numeral (r+2)) 0))))

end Matching.Adversary.Run.Print.DirectPrinter

namespace Matching.Adversary.Run.Number

open Source
open Tape (Machine Stops DecidesAt)
variable {r : Nat}

def compile (h : 2 ≤ r) : Compiler output (Numeral.Restricted (r+2)) Solvable where
  build c := Numeral.fixed r c.machine
  printer := @outputProgram Controller controllerCode (fun c => Numeral.fixed r c.machine)
    (@Print.DirectPrinter.print_number Controller controllerCode (fun c => c) r
      (Builds.input controllerCode))
  promise c := Numeral.shape r c.machine
  correct c := Numeral.reduction h c.machine

def pureCompile (h : 2 ≤ r) : Compiler output (Numeral.Restricted (r+2)) (Marker.PureSolves 0 9) where
  build := (compile h).build
  printer := (compile h).printer
  promise := (compile h).promise
  correct c := Numeral.pure_reduction h c.machine

def atNumeral {V : Problem → Prop}
    (c : ∀ {k : Nat}, 2 ≤ k → Compiler output (Numeral.Restricted (k+2)) V)
    (n : Nat) (d : 4 ≤ n) : Compiler output (Numeral.Restricted n) V := by
  rw [← Nat.sub_add_cancel (show 2 ≤ n by omega)]
  exact c (by omega)

theorem reduction (n : Nat) (d : 4 ≤ n) (M : Machine) :
    ∃ F : Bits → Problem, Words (cells truth) (fun w => output (F w)) ∧
      ∀ w, Numeral.Restricted n (F w) ∧ (Stops M w true ↔ Solvable (F w)) :=
  (atNumeral compile n d).reduction M

theorem diagonal (n : Nat) (d : 4 ≤ n) (M : Machine) :
    ∃ P, Numeral.Restricted n P ∧ (Stops M (output P) false ↔ Solvable P) :=
  (atNumeral compile n d).self M false

/-- For every fixed n ≥ 4, one order-nine unknown with one written
head occurrence before and after normalization suffices. -/
theorem undecidable (n : Nat) (d : 4 ≤ n) (M : Machine) :
    ¬ ∀ P, Numeral.Restricted n P → DecidesAt M (output P) (Solvable P) :=
  (atNumeral compile n d).undecidable M

theorem pure_undecidable (n : Nat) (d : 4 ≤ n) (M : Machine) :
    ¬ ∀ P, Numeral.Restricted n P → DecidesAt M (output P) (Marker.PureSolves 0 9 P) :=
  (atNumeral pureCompile n d).undecidable M

theorem open_undecidable (n : Nat) (d : 4 ≤ n) (M : Machine) :
    ¬ ∀ P, Numeral.Restricted n P → DecidesAt M (output P) (OpenSolvable P) := by
  intro h
  apply undecidable n d M
  intro P k
  rw [← Matching.open_iff]
  exact h P k

theorem negative_unrecognizable (n : Nat) (d : 4 ≤ n) (M : Machine) :
    ¬ ∀ P, Numeral.Restricted n P → (Stops M (output P) true ↔ ¬ Solvable P) :=
  (atNumeral compile n d).negative_unrecognizable M

end Matching.Adversary.Run.Number
