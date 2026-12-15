import QFEquation

/-! # Recover an accepting action log from an arbitrary solution

An external evaluation of the given substitution suffices. No
normalization, inspection of a proposed run or search through
different replacement terms is needed by the recovering function.
A natural number stores the four actions as digits with a separate
zero for the empty list. This lets us use exactly the same body as
in all numerical tests. We do not add the evaluator to the equation.
-/

namespace Matching.Adversary.Five

open Source (Action Log)

def digit : Action → Nat
  | .put false => 0
  | .put true => 1
  | .get false => 2
  | .get true => 3

def letter : Nat → Action
  | 0 => .put false
  | 1 => .put true
  | 2 => .get false
  | _ => .get true

def prefixAction (a : Action) (n : Nat) := 4 * n + digit a + 1

def encodeLog : Log → Nat
  | [] => 0
  | a :: l => prefixAction a (encodeLog l)

def decodeLog : Nat → Log
  | 0 => []
  | n+1 => letter (n % 4) :: decodeLog (n / 4)
termination_by n => n
decreasing_by omega

theorem log_inverse (l : Log) : decodeLog (encodeLog l) = l := by
  induction l with
  | nil => rw [encodeLog,decodeLog]
  | cons a l ih =>
    have bound : digit a < 4 := by cases a with | put b | get b => cases b <;> decide
    have eq : letter (digit a) = a := by cases a with | put b | get b => cases b <;> rfl
    rw [encodeLog,prefixAction,decodeLog,
      show (4 * encodeLog l + digit a) % 4 = digit a by omega,
      show (4 * encodeLog l + digit a) / 4 = encodeLog l by omega,eq,ih]

variable {m : Nat} {M : Queue.Machine m} {F T : Type}

def collect (M : Queue.Machine m) : Ops (Move m) (End M) Nat where
  bad := 3
  stop := fun _ u _ => u .a 0
  move := fun a u _ k =>
    let rest := k (set 3 .a id) (black 3)
    k (set 3 .a (constU (u .a (prefixAction (action a) rest)))) (black 3)

theorem collect_enters (M : Queue.Machine m) : Enters (collect M) :=
  fun _ _ _ _ => ⟨_,_,rfl⟩

theorem collect_run {t : Body (Move m) (End M) F T} {r : F} {ρ : T → Option Nat}
    {n : Nat} {p : Trace M} (h : Presents Move.get t r ρ n p)
    (u : F → Frame Nat) (b : T → B Nat) :
    run (collect M) u b void t = u r .a (encodeLog (logOf p)) := by
  induction h with
  | stop d _ =>
    rw [run,reads_frame d _ (collect_enters M)]
    rfl
  | skip _ ih =>
    rw [run]
    exact ih _ _
  | keep f _ _ ih =>
    rw [run,reads_frame f _ (collect_enters M)]
    simp only [collect] at ih ⊢
    rw [ih]
    simp only [ih,push,set,↓reduceIte,constU,id_eq]
    rfl

/-- A total operation on all typed replacements. Its correctness
guarantee applies to every replacement that solves the equation. -/
def recover (M : Queue.Machine m) (X : Tm [] (GoalTy M)) : Log :=
  decodeLog (answer (collect M) (ports M) (eval failAt blank X)
    (set 3 .a id) (fun _ _ => 3))

theorem recover_script {w : Program M Unit} {plan : Trace M} (fit : Fits initial 1 w plan) :
    recover M (realizeScript w (ports_complete M)).term = logOf plan := by
  have e := render_closed fit (ports_complete M)
  unfold recover
  erw [e,collect_run (fit_presents fit ())]
  exact log_inverse _

theorem recover_valid (M : Queue.Machine m) (σ : Sub (Only M) [])
    (h : Solves (equation M) σ) : ValidLog M (recover M (σ .vz)) := by
  obtain ⟨t,b⟩ := uniform_body (ports M) (σ .vz)
  have ok := accepted_of_passes ((solves_body M σ t b).mp h)
  obtain ⟨p,v,runOK⟩ := accepted_log ok
  rw [recover,b _ rfl,collect_run v]
  change ValidLog M (decodeLog (encodeLog (logOf p)))
  rwa [log_inverse]

instance validLogDec (M : Queue.Machine m) (l : Log) : Decidable (ValidLog M l) := by
  unfold ValidLog Source.accepts
  infer_instance

/-- A total builder from original action lists. The returned term
carries its purity and order certificate. -/
def compileLog (M : Queue.Machine m) (l : Log) : Option (Piece [] (GoalTy M)) :=
  if h : ValidLog M l then
    some (realizeScript (logProgram M l h) (ports_complete M))
  else none

theorem compile_valid {l : Log} (h : ValidLog M l) :
    ∃ X, compileLog M l = some X ∧ Solves (equation M) (Matching.push X.term empty) ∧
      recover M X.term = l := by
  obtain ⟨p,fit,e,ok⟩ := witness_of_log h
  rw [compileLog,dite_eq_left h]
  exact ⟨_,rfl,script_solves M fit ok,(recover_script fit).trans e⟩

theorem compile_none (M : Queue.Machine m) (l : Log) :
    compileLog M l = none ↔ ¬ ValidLog M l := by
  unfold compileLog
  split <;> simp_all

/-- Exact image of the solution set. There may be many syntactically
different solutions with the same log. -/
theorem log_image (M : Queue.Machine m) (l : Log) :
    ValidLog M l ↔ ∃ σ : Sub (Only M) [], Solves (equation M) σ ∧ recover M (σ .vz) = l := by
  constructor
  · intro v
    obtain ⟨X,_,e,r⟩ := compile_valid v
    exact ⟨Matching.push X.term empty,e,r⟩
  · rintro ⟨σ,e,rfl⟩
    exact recover_valid M σ e

variable {Γ : Ctx}

def shut : Sub Γ [] := fun {a} _ => spare [] a

def recoverOpen (M : Queue.Machine m) (X : Tm Γ (GoalTy M)) : Log :=
  recover M (sub shut X)

theorem recover_open_valid (M : Queue.Machine m) (σ : Sub (Only M) Γ)
    (h : Conv (sub σ (equation M).lhs) (sub empty (equation M).rhs)) :
    ValidLog M (recoverOpen M (σ .vz)) := by
  have e := h.subst shut
  erw [Powers.closed_sub,sub_sub] at e
  exact recover_valid M (fun i => sub shut (σ i)) e

end Matching.Adversary.Five
