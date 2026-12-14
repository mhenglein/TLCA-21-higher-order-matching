import AdvDirectConverse

/-! # Winning plans give direct witnesses

On the rows that matter to an honest plan the old wire sends one to
one. This is true even of game positions where the plan loses. A SAME
test needs care. It samples only the pair of its own colour, so we need
the statement there only for the constant assignment of that colour. -/

namespace Matching.Adversary.Direct

open Probe Arena Arena.Paths Arena.Code
open Probe.Level (one two big)
open Powers (Model count offset Tape Counts dark black)
open Trim (o U C A)
open Trace (Base)
variable {I J K : Type} {d n m l : Nat} {a b : Ty} {Γ : Ctx}
variable {B : Board (Fin d)}

open Powers (nil numeral)
variable {P : Palette (Fin d)}

def normalRow (r : TestRow d n) := ∀ c, r.mode = .same c → r.slots = constant c

theorem same_normal (c : Fin d) : normalRow (n := n) (same c) := by
  intro b e
  cases e
  rfl

theorem wire_one (B : Board (Fin d)) (P : Palette (Fin d)) (p : Plan n)
    (r : TestRow d n) (h : normalRow r) : wire B P p r one = one := by
  induction p with
  | stop i =>
    rcases r with ⟨m,x⟩
    cases m with
    | high | low | kill => rfl
    | mix => exact congrFun (wire_mix (.stop i) x) one
    | same c =>
      obtain rfl := h c rfl
      exact wire_same _ _
    | group => exact wire_group _ _ _
    | game b =>
      apply (singleton_port (.game b) (x i)
        (fun j => pick ((B.game b).accept j) one)).trans
      unfold pick
      split <;> rfl
  | step a i j p ih =>
    rcases r with ⟨m,x⟩
    cases m with
    | high | low | kill =>
      exact ih (more ⟨_,x⟩ (B.ghost,B.ghost)) (fun _ e => by cases e)
    | mix => exact congrFun (wire_mix (.step a i j p) x) one
    | same c =>
      obtain rfl := h c rfl
      exact wire_same _ _
    | group => exact wire_group _ _ _
    | game b =>
      let u := children (wire B P p) (game b x)
      have k (i) : u i one = one := ih (more (game b x) i) (fun _ e => by cases e)
      let v := fun i j => entry u ((B.game b).next a i j) one
      apply (singleton_port (.game b) (x i)
        (fun q => port (.game b) (x j) (v q))).trans
      apply (singleton_port (.game b) (x j) (v (x i))).trans
      unfold v
      cases (B.game b).next a (x i) (x j) with
      | none => rfl
      | some f => exact (congrArg (u (f true)) (k (f false))).trans (k _)

def protect (w : Wires (Fin d) n) : Wires (Fin d) n := fun r => timesSquare (w r)

def actualWire (B : Board (Fin d)) (P : Palette (Fin d)) :
    {n : Nat} → Plan n → Wires (Fin d) n
  | _, .stop i => protect (stop B (literal i))
  | _, .step a i j p => protect (step B P a (literal i) (literal j) (actualWire B P p))

theorem protect_gate {w : Wires (Fin d) n} (h : Gate B w) : Gate B (protect w) :=
  let k := h.compose (gate_fixed B one)
  (k.product k).product h

theorem actual_gate (B : Board (Fin d)) (P : Palette (Fin d)) (p : Plan n) :
    Gate B (actualWire B P p) := by
  induction p with
  | stop i => exact protect_gate (stop_gate P.triple (mask_circuit B i))
  | step a i j p ih =>
    exact protect_gate (step_gate P a (mask_circuit B i) (mask_circuit B j) ih)

theorem plain {w : Wire} (h : w one = one) : timesSquare w = w := by
  funext x
  unfold timesSquare
  rw [h]
  cases w x <;> rfl

theorem honest (B : Board (Fin d)) (P : Palette (Fin d)) (p : Plan n)
    (r : TestRow d n) (h : normalRow r) : actualWire B P p r = wire B P p r := by
  suffices e : actualWire B P p r = timesSquare (wire B P p r) from
    e.trans (plain (wire_one B P p r h))
  induction p with
  | stop => rfl
  | @step n a i j p ih =>
    apply congrArg timesSquare
    have eq (r : TestRow _ _) (k : normalRow r) : actualWire B P p r = wire B P p r :=
      (ih r k).trans (plain (wire_one B P p r k))
    by_cases y : ∃ c, r.mode = .same c
    · obtain ⟨c,e⟩ := y
      have a : r = same c := by
        obtain ⟨m,x⟩ := r
        exact congr (congrArg Row.mk e) (h c e)
      subst r
      have j' : normalRow (more (same c) (c,c) : TestRow d (n+2)) := by
        unfold same
        rw [more_constant]
        exact same_normal _
      exact congrArg (fun u => verify u (other c (literal i (same c)) two)
        (other c (literal j (same c)) two)) (eq _ j')
    · exact congrArg (stepAt B P a r.mode (literal i r) (literal j r))
        (funext fun u => eq (more r u) (fun c e => (y ⟨c,e⟩).elim))

theorem actual_pass (p : Plan n) {q : Demand (Fin d) n}
    (h : ∀ b x, q b x → plays (B.game b) p x) : Pass B q (actualWire B P p) := by
  have k : Pass B q (wire B P p) := play_pass p h
  constructor
  · intro r a
    have v : normalRow r := by cases a <;> intro _ e <;> cases e
    rw [honest B P p r v]
    exact k.yes a
  · intro r a
    have v : normalRow r := by
      cases a with
      | same => exact same_normal _
      | group => exact fun _ e => by cases e
    rw [honest B P p r v]
    exact k.no a
  · rw [honest B P p (kill B) (fun _ e => by cases e)]
    exact k.close

/-! Compile the plan to a term. The two earlier slots are explicit
arguments. Each branch adds two slots and preserves all older ones. -/

theorem halt_acts (B : Board (Fin d)) (m : Mode (Fin d))
    {s v} (h : Reads s v) : Acts (timesSquare (stopAt B m s)) (halt B m v) := by
  intro i
  obtain ⟨j,e⟩ := sample_ok h
  unfold halt
  rw [test_pos,e,test_pos]
  exact finish_acts B m h i

theorem action_acts (B : Board (Fin d)) (P : Palette (Fin d)) (a : Act) (m : Mode (Fin d))
    (g : Fin d) {s t : Port (Fin d)} {u : Children (Fin d)} {v w : State d}
    {f : Model (Branch d)} (h : Reads s v) (k : Reads t w)
    (l : ∀ i, Acts (u i) (call m f i)) :
    Acts (timesSquare (stepAt B P a m s t u)) (action B P a m g v w f) := by
  intro i
  obtain ⟨j,e⟩ := sample_ok h
  obtain ⟨j',e'⟩ := sample_ok k
  obtain ⟨y,b⟩ := child_ok l (g,g)
  unfold action tryChild
  rw [test_pos,e,test_pos,e',test_pos,b,test_pos]
  exact visit_acts B P a m h k l i

structure Frame (Γ : Ctx) (d n : Nat) where
  stopVar : Var Γ (Finish d)
  cmd : Act → Var Γ (Visit d)
  slot : Env (Var Γ (Box d)) n

def below (f : Frame Γ d n) : Frame (Box d :: Box d :: Γ) d (n+2) where
  stopVar := .vs (.vs f.stopVar)
  cmd a := .vs (.vs (f.cmd a))
  slot := bind (moveNames (fun i => Var.vs (Var.vs i)) f.slot) (.vs .vz,.vz)

def program {d : Nat} : {n : Nat} → {Γ : Ctx} → Frame Γ d n → Plan n → Tm Γ A
  | _, _, f, .stop i => .app (.var f.stopVar) (.var (f.slot i))
  | _, _, f, .step a i j p =>
    .app (.app (.app (.var (f.cmd a)) (.var (f.slot i))) (.var (f.slot j)))
      (.lam (.lam (program (below f) p)))

structure Assigned (B : Board (Fin d)) (P : Palette (Fin d)) (r : TestRow d n)
    (f : Frame Γ d n) (z : Assignment Counts Γ) : Prop where
  stopVar : z f.stopVar = halt B r.mode
  cmd : ∀ a, z (f.cmd a) = action B P a r.mode (r.slots none)
  slot : ∀ i, z (f.slot i) = token r.mode (r.slots i)

def pushPair (r : TestRow d n) (i : Fin d × Fin d) (z : Assignment Counts Γ) :
    Assignment Counts (Box d :: Box d :: Γ) :=
  extend (a := Box d) (token r.mode i.2) (extend (a := Box d) (token r.mode i.1) z)

theorem assign_pair {r : TestRow d n} {f : Frame Γ d n} {z : Assignment Counts Γ}
    (h : Assigned B P r f z) (i : Fin d × Fin d) :
    Assigned B P (more r i) (below f) (pushPair r i z) := by
  refine ⟨h.stopVar,h.cmd,?_⟩
  intro j
  rcases j with _|j
  · exact h.slot none
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact h.slot (some j)

theorem eval_program (p : Plan n) {r : TestRow d n} {f : Frame Γ d n}
    {z : Assignment Counts Γ} (h : Assigned B P r f z) :
    Acts (actualWire B P p r) (eval dark z (program f p)) := by
  induction p generalizing Γ with
  | stop i =>
    change Acts _ (z f.stopVar (z (f.slot i)))
    erw [h.stopVar,h.slot]
    exact halt_acts B _ (token_reads _ _)
  | step a i j p ih =>
    let cb : Tm Γ (Branch d) := .lam (.lam (program (below f) p))
    change Acts _ (z (f.cmd a) (z (f.slot i)) (z (f.slot j)) (eval dark z cb))
    erw [h.cmd,h.slot,h.slot]
    exact action_acts B P a _ _ (u := children (actualWire B P p) r)
      (token_reads _ _) (token_reads _ _) (fun q => ih (assign_pair h q))

abbrev Root (d : Nat) := [Visit d, Visit d, Visit d, Finish d, Box d, Box d]

def initial (d : Nat) : Frame (Root d) d 1 where
  stopVar := .vs (.vs (.vs .vz))
  cmd
    | .get => .vz
    | .put false => .vs .vz
    | .put true => .vs (.vs .vz)
  slot := begin (.vs (.vs (.vs (.vs (.vs .vz))))) (.vs (.vs (.vs (.vs .vz))))

def rootEnv (B : Board (Fin d)) (P : Palette (Fin d)) (r : TestRow d 1) :
    Assignment Counts (Root d) :=
  let op := fun a => action B P a r.mode (r.slots none)
  extend (op .get) (extend (op (.put false)) (extend (op (.put true)) (extend (halt B r.mode)
    (extend (token r.mode (r.slots (some 0))) (extend (token r.mode (r.slots none)) nil)))))

theorem at_root (B : Board (Fin d)) (P : Palette (Fin d)) (r : TestRow d 1) :
    Assigned B P r (initial d) (rootEnv B P r) := by
  refine ⟨rfl,?_,?_⟩
  · rintro (_|_)
    · next b => cases b <;> rfl
    · rfl
  · rintro (_|j)
    · rfl
    · have a : j = 0 := Subsingleton.elim _ _
      subst j
      rfl

def witness (d : Nat) (p : Plan 1) : Tm [] (Goal d) :=
  .lam (.lam (.lam (.lam (.lam (.lam (program (initial d) p))))))

theorem witness_acts (B : Board (Fin d)) (P : Palette (Fin d)) (p : Plan 1)
    (r : TestRow d 1) :
    Acts (actualWire B P p r) (run B P (eval dark nil (witness d p)) r) :=
  eval_program p (at_root B P r)

theorem solves (B : Board (Fin d)) (P : Palette (Fin d)) (p : Plan 1)
    (h : ∀ b, plays (B.game b) p (start B b)) :
    Solves (equation B P) (push (witness d p) empty) := by
  have pass : Pass B (request B) (actualWire B P p) := by
    apply actual_pass
    rintro b x rfl
    exact h b
  apply (solve_iff B P _).mpr
  exact (Pack.reads_two (Pack.exact_total (witness_acts B P p) _)).mpr
    ((Pack.passes (actual_gate B P p).shape).mpr pass)

theorem board_equation (B : Board (Fin d)) (P : Palette (Fin d)) :
    common B ↔ Solvable (equation B P) :=
  ⟨fun ⟨p,h⟩ => ⟨_,solves B P p h⟩,converse B P⟩

theorem reduction (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ Solvable (fixed M) :=
  (board_iff M).trans (board_equation (board M) (canonical (m+6)))

theorem goal_order (k : Nat) : (Goal (k+1)).order = 7 := by
  have box : (Box (k+1)).order = 4 := by
    have h := box_order k
    change max 4 (Box k).order = 4
    omega
  have s : (Visit (k+1)).order = 6 := by
    change max ((Box (k+1)).order + 1) (max ((Box (k+1)).order + 1)
      (max ((max ((Box (k+1)).order + 1) (max ((Box (k+1)).order + 1) 4)) + 1) 4)) = 6
    rw [box]
    rfl
  change max ((Box (k+1)).order + 1) (max ((Box (k+1)).order + 1)
    (max ((max ((Box (k+1)).order + 1) 4) + 1)
    (max ((Visit (k+1)).order + 1) (max ((Visit (k+1)).order + 1)
      (max ((Visit (k+1)).order + 1) 4))))) = 7
  rw [box,s]
  rfl

theorem one_unknown (M : Queue.Machine m) :
    (fixed M).unknowns = [Goal (m+9)] ∧ (Goal (m+9)).order = 7 ∧
    (fixed M).result = C ∧ (fixed M).rhs = numeral 2 :=
  ⟨rfl,goal_order (m+8),rfl,rfl⟩

theorem open_reduction (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ OpenSolvable (fixed M) :=
  (reduction M).trans (Matching.open_iff _).symm

end Matching.Adversary.Direct
