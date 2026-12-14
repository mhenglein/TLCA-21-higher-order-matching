import AdvSyntaxWalk
import AdvControl

/-! # From successful tests to a plan and back -/

/-! Evaluate a straight plan in any engine. In the numerical engine,
every branch supplies a genuine positive answer on positive inputs,
even when the game would reject that branch. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {a : Act}
  {s t : State d} {u : Replies d} {v : Port (Fin d)} {w : Children (Fin d)}

def interpret {T : Ty} (e : Engine D T) : {n : Nat} → Plan n → Row D n → Model A
  | _, .stop i, r => e.done r.mode (r.slots none) (e.token r.mode (r.slots i))
  | _, .step a i j w, r => e.join r.mode (r.slots none) a
      (e.token r.mode (r.slots i)) (e.token r.mode (r.slots j))
      (fun p => interpret e w (more r p))

def wire (B : Board (Fin d)) (P : Palette (Fin d)) : {n : Nat} → Plan n → Wires (Fin d) n
  | _, .stop i => stop B (literal i)
  | _, .step a i j w => step B P a (literal i) (literal j) (wire B P w)

theorem interpret_acts (B : Board (Fin d)) (P : Palette (Fin d)) (p : Plan n) (r : Row (Fin d) n) :
    Acts (wire B P p r) (interpret (engine B P) p r) := by
  induction p with
  | stop i => exact answer_acts (stop_acts (token_reads r.mode (r.slots i)) B r.mode)
  | step a i j w ih =>
    exact answer_acts (step_acts (token_reads r.mode (r.slots i))
      (token_reads r.mode (r.slots j)) (w := children (wire B P w) r)
      (u := fun z => interpret (engine B P) w (more r z)) (fun z => ih (more r z)) B P a r.mode)

theorem wire_hi (p : Plan n) : wire B P p (hi B) = id := by
  induction p with
  | stop => rfl
  | step _ _ _ _ h =>
    rw [wire,hi,step_canonical _ (Or.inl rfl)]
    exact h

theorem wire_lo (p : Plan n) : wire B P p (lo B) = id := by
  induction p with
  | stop => rfl
  | step _ _ _ _ h =>
    rw [wire,lo,step_canonical _ (Or.inr (Or.inl rfl))]
    exact h

theorem wire_kill (p : Plan n) : wire B P p (kill B) = off := by
  induction p with
  | stop => rfl
  | step _ _ _ _ h =>
    rw [wire,kill,step_canonical _ (Or.inr (Or.inr rfl))]
    exact h

theorem diag_literal (i : Name n) (x : Env (Fin d) n) :
    diag (literal i (mix x)) = id := funext fun _ => singleton_port .mix (x i) _

theorem wire_mix (p : Plan n) (x : Env (Fin d) n) : wire B P p (mix x) = id := by
  induction p with
  | stop i => exact diag_literal i x
  | step a i j w ih =>
    change diag (literal i (mix x)) ∘ diag (literal j (mix x)) ∘
      sequence (children (wire B P w) (mix x)) P.pairs = id
    rw [diag_literal,diag_literal]
    exact sequence_id (fun z => ih (bind x z)) _

end Matching.Adversary.Arena.Code

/-! A literal plan satisfies every calibration. A game demands
the identity wire only when the plan wins at the prescribed profile. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {a : Act}
  {s t : State d} {u : Replies d} {v : Port (Fin d)} {w : Children (Fin d)}

theorem verify_ok {f x y} (p : x = one) (q : y = one) (h : f one = one) :
    verify f x y one = one := by
  subst x; subst y
  exact (mul_cold _ _).mpr ⟨rfl,h⟩

theorem wire_same (p : Plan n) (c : Fin d) : wire B P p (same c) one = one := by
  induction p with
  | stop => exact (mul_cold _ _).mpr ⟨rfl,same_port _⟩
  | step a i j w ih =>
    have h : wire B P w (more (same c) (c,c)) one = one := by
      unfold same
      rw [more_constant]
      exact ih
    exact verify_ok (same_port c) (same_port c) h

theorem wire_group (p : Plan n) (c : Fin d) (x : Env (Fin d) n) :
    wire B P p (group c x) one = one := by
  induction p with
  | stop i => exact (mul_cold _ _).mpr ⟨rfl,group_port c (x i)⟩
  | step a i j w ih =>
    exact verify_ok (group_port c (x i)) (group_port c (x j))
      (product_unit (v := children (wire B P w) (group c x)) (fun z => ih (bind x z)) P.pairs)

theorem wire_game (p : Plan n) (b : Bool) (x : Env (Fin d) n)
    (h : plays (B.game b) p x) : wire B P p (game b x) = id := by
  induction p with
  | stop i =>
    funext z
    apply (singleton_port (.game b) (x i)
      (fun j => pick ((B.game b).accept j) z)).trans
    change (B.game b).accept (x i) = true at h
    rw [h]
    rfl
  | step a i j w ih =>
    obtain ⟨f,e,k⟩ := h
    let v := children (wire B P w) (game b x)
    have l (z) : v (f z) = id := ih _ (k z)
    funext z
    let m (q) := fun t => entry v ((B.game b).next a q t) z
    apply (singleton_port (.game b) (x i)
      (fun q => port (.game b) (x j) (m q))).trans
    apply (singleton_port (.game b) (x j) (m (x i))).trans
    unfold m
    rw [e,entry,l,l]
    rfl

theorem play_pass (p : Plan n) {q : Demand (Fin d) n}
    (h : ∀ b x, q b x → plays (B.game b) p x) : Pass B q (wire B P p) := by
  constructor
  · intro r k
    cases k with
    | high => rw [wire_hi]; exact id_fix
    | low => rw [wire_lo]; exact id_fix
    | mix => rw [wire_mix]; exact id_fix
    | game b x e => rw [wire_game p b x (h b x e)]; exact id_fix
  · intro r k
    cases k with
    | same => exact wire_same _ _
    | group => exact wire_group _ _ _
  · rw [wire_kill]
    rfl

end Matching.Adversary.Arena.Code

/-! A plan is a term with one free variable for each accessible
register and command. All these variables will be bound. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {T : Ty} {e : Engine D T} {r : Row D n}

structure Frame (Γ : Ctx) (T : Ty) (n : Nat) where
  finish : Var Γ (Halt T)
  command : Act → Var Γ (Step T)
  slot : Env (Var Γ T) n

def descend (f : Frame Γ T n) : Frame (T :: T :: Γ) T (n+2) where
  finish := .vs (.vs f.finish)
  command a := .vs (.vs (f.command a))
  slot := bind (moveNames (fun i => Var.vs (Var.vs i)) f.slot) (.vs .vz,.vz)

def program {T : Ty} : {n : Nat} → {Γ : Ctx} → Frame Γ T n → Plan n → Tm Γ Out
  | _, _, f, .stop i => .app (.var f.finish) (.var (f.slot i))
  | _, _, f, .step a i j p =>
    .app (.app (.app (.var (f.command a)) (.var (f.slot i))) (.var (f.slot j)))
      (.lam (.lam (program (descend f) p)))

def endCall (e : Engine D T) (r : Row D n) : Model (Halt T) :=
  fun t k => k (e.done r.mode (r.slots none) t)

structure Assigned (e : Engine D T) (r : Row D n) (f : Frame Γ T n)
    (z : Assignment Counts Γ) : Prop where
  finish : z f.finish = endCall e r
  command : ∀ a, z (f.command a) = e.action r.mode (r.slots none) a
  slot : ∀ i, z (f.slot i) = e.token r.mode (r.slots i)

def lifted (e : Engine D T) (r : Row D n) (i : D × D) (z : Assignment Counts Γ) : Assignment Counts (T :: T :: Γ) :=
  extend (a := T) (e.token r.mode i.2) (extend (a := T) (e.token r.mode i.1) z)

theorem assigned_descend {f : Frame Γ T n} {z : Assignment Counts Γ} (h : Assigned e r f z)
    (i : D × D) : Assigned e (more r i) (descend f) (lifted e r i z) := by
  refine ⟨h.finish,h.command,?_⟩
  intro j
  rcases j with _|j
  · exact h.slot none
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact h.slot (some j)

theorem eval_program (p : Plan n) {f : Frame Γ T n} {z : Assignment Counts Γ}
    (h : Assigned e r f z) (k : Model Obs) :
    eval dark z (program f p) k = k (interpret e p r) := by
  induction p generalizing Γ k with
  | stop i =>
    change z f.finish (z (f.slot i)) k = _
    erw [h.finish,h.slot]
    rfl
  | step a i j p ih =>
    let cb : Tm Γ (Child T) := .lam (.lam (program (descend f) p))
    change z (f.command a) (z (f.slot i)) (z (f.slot j)) (eval dark z cb) k = _
    erw [h.command,h.slot,h.slot]
    apply e.returns (v := fun q => interpret e p (more r q))
    intro q y
    exact ih (assigned_descend h q) y

end Matching.Adversary.Arena.Code

/-! The extra register has a literal implementation. An initial
callback escapes immediately to the outer observer, keeping its
first argument in scope while the plan runs. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {T : Ty} {e : Engine D T} {r : Row D n}

abbrev Outer (T : Ty) := [Obs,Step T,Step T,Step T,Halt T,T]
abbrev Inner (T : Ty) := Obs :: T :: T :: Outer T

def startFrame (T : Ty) : Frame (Inner T) T 1 where
  finish := .vs (.vs (.vs (.vs (.vs (.vs (.vs .vz))))))
  command
    | .get => .vs (.vs (.vs (.vs .vz)))
    | .put false => .vs (.vs (.vs (.vs (.vs .vz))))
    | .put true => .vs (.vs (.vs (.vs (.vs (.vs .vz)))))
  slot := begin (.vs (.vs .vz)) (.vs (.vs (.vs (.vs (.vs (.vs (.vs (.vs .vz))))))))

def firstCall (T : Ty) (p : Plan 1) : Tm (Outer T) (Child T) :=
  .lam (.lam (.lam (.app (program (startFrame T) p) (.var (.vs (.vs (.vs .vz)))))))

def initialSlot (T : Ty) : Tm (Outer T) T := .var (.vs (.vs (.vs (.vs (.vs .vz)))))

def witness (T : Ty) (p : Plan 1) : Tm [] (Goal T) :=
  .lam (.lam (.lam (.lam (.lam (.lam
    (.app (.app (.app (.app (.var (.vs .vz)) (initialSlot T)) (initialSlot T))
      (firstCall T p)) (.var .vz)))))))

def outerEnv (e : Engine D T) (w : Row D 1) (k : Model Obs) : Assignment Counts (Outer T) :=
  let g := w.slots none
  extend k (extend (e.action w.mode g .get) (extend (e.action w.mode g (.put false))
    (extend (e.action w.mode g (.put true)) (extend (endCall e w)
    (extend (e.token w.mode (w.slots (some 0))) nil)))))

def innerEnv (e : Engine D T) (w : Row D 1) (k l : Model Obs) : Assignment Counts (Inner T) :=
  let g := e.token w.mode (w.slots none)
  extend l (extend g (extend g (outerEnv e w k)))

theorem assigned_start (e : Engine D T) (w : Row D 1) (k l : Model Obs) :
    Assigned e w (startFrame T) (innerEnv e w k l) := by
  refine ⟨rfl,?_,?_⟩
  · rintro (_|_)
    · next b => cases b <;> rfl
    · rfl
  · rintro (_|j)
    · rfl
    · have a : j = 0 := Subsingleton.elim _ _
      subst j
      rfl

theorem run_witness (e : Engine D T) (p : Plan 1) (w : Row D 1) (k : Model Obs) :
    execute e (eval dark nil (witness T p)) w k = k (interpret e p w) := by
  apply e.escapes w.mode (w.slots none) .get (e.token w.mode (w.slots (some 0)))
    (e.token w.mode (w.slots (some 0))) (eval dark (outerEnv e w k) (firstCall T p)) k
  intro l
  exact eval_program p (assigned_start e w k l) k

end Matching.Adversary.Arena.Code

/-! Enumerate the finite root tests. There are two free choices of
colour in a mixed or grouped root row, one for each initial slot. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

def start (B : Board D) (b : Bool) := begin B.ghost (B.game b).initial
def request (B : Board D) : Demand D 1 := fun b v => v = start B b

theorem winning_iff (B : Board D) : Winning B (request B) ↔ common B :=
  ⟨fun ⟨p,h⟩ => ⟨p,fun i => h i _ rfl⟩,
    fun ⟨p,h⟩ => ⟨p,fun i v e => (show v = start B i from e).symm ▸ h i⟩⟩

def profiles (P : Palette D) : List (Env D 1) := P.pairs.map (fun p => begin p.1 p.2)

theorem complete (P : Palette D) (v : Env D 1) : v ∈ profiles P := by
  refine List.mem_map.mpr ⟨(v none,v (some 0)),P.covers _,?_⟩
  funext j
  rcases j with _|i
  · rfl
  · have k : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

def acceptRows (B : Board D) (P : Palette D) : List (Row D 1) :=
  hi B :: lo B :: game false (start B false) :: game true (start B true) ::
    (profiles P).map mix

def guardRows (P : Palette D) : List (Row D 1) :=
  P.all.flatMap (fun c => same c :: (profiles P).map (group c))

theorem acceptRows_iff (B : Board D) (P : Palette D) (r : Row D 1) :
    r ∈ acceptRows B P ↔ Hit B (request B) r := by
  constructor
  · intro h
    simp only [acceptRows,List.mem_cons,List.mem_map] at h
    rcases h with rfl|rfl|rfl|rfl|⟨u,_,rfl⟩
    · exact .high
    · exact .low
    · exact .game _ _ rfl
    · exact .game _ _ rfl
    · exact .mix u
  · intro h
    cases h with
    | high | low => simp [acceptRows]
    | mix u =>
      simp only [acceptRows,List.mem_cons,List.mem_map]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u,complete P _,rfl⟩)))
    | game b v e =>
      unfold request at e
      subst v
      cases b <;> simp [acceptRows]

theorem guardRows_iff (P : Palette D) (r : Row D 1) : r ∈ guardRows P ↔ Paths.Neg r := by
  simp only [guardRows,List.mem_flatMap,List.mem_map,List.mem_cons]
  constructor
  · rintro ⟨c,_,rfl|⟨v,_,rfl⟩⟩
    · exact .same c
    · exact .group c v
  · intro h
    cases h with
    | same c => exact ⟨c,P.full c,.inl rfl⟩
    | group c u => exact ⟨c,P.full c,.inr ⟨u,complete P u,rfl⟩⟩

structure Trial (D : Type) where
  row : Row D 1
  input : Level
  goal : Level

def trials (B : Board D) (P : Palette D) : List (Trial D) :=
  ⟨kill B,two,one⟩ ::
    ((acceptRows B P).flatMap (fun r => [⟨r,one,one⟩,⟨r,two,two⟩]) ++
    (guardRows P).map (fun r => ⟨r,one,one⟩))

theorem all_trials (B : Board D) (P : Palette D) (F : Trial D → Prop) :
    (∀ j ∈ trials B P, F j) ↔
    F ⟨kill B,two,one⟩ ∧
    (∀ r, Hit B (request B) r → F ⟨r,one,one⟩ ∧ F ⟨r,two,two⟩) ∧
    (∀ r, Paths.Neg r → F ⟨r,one,one⟩) := by
  have e : (∀ j ∈ [], F j) ↔ True := by simp
  simp only [trials,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_flatMap,
    List.forall_mem_map,e,and_true,acceptRows_iff,guardRows_iff]

end Matching.Adversary.Arena.Code

/-! Primitives must be closed row by row and preserve the numerical
relation after any renaming of slots, including identification with
the extra name used for escapes. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

variable {B : Board (Fin d)} {a : Ty} {x : Row (Fin d) n → Model a}

def Allows (B : Board (Fin d)) (a : Ty) (x : Row (Fin d) n → Model a) :=
  (∀ r, closed a (x r)) ∧ ∀ {m} (ρ : Index n m) (I : Type),
    Probe.Good (Gate B) (I := I) a (fun z _ => x (pull ρ z.1))

def language (B : Board (Fin d)) : Language (Fin d) where
  atom := Allows B
  reindex := by
    intro n m a x h ρ
    refine ⟨fun w => h.1 _,?_⟩
    intro j τ I
    dsimp only
    simp only [pull_comp]
    exact h.2 (compIndex ρ τ) I

theorem pull_self (w : Row D n) : pull some w = w := by
  rcases w with ⟨m,u⟩
  unfold pull
  congr 1
  funext i
  cases i <;> rfl

theorem basis (B : Board (Fin d)) : Basis (n := n) (language B) (Gate B) := by
  constructor
  · exact fun h => h.1
  · intro a I v h
    have p := h.2 (m := n) some I
    simp only [pull_self] at p
    exact p

theorem term_pull {L : Language D} {v : Row D n → Model a} (p : Term L a v) (ρ : Index n m) :
    Term L a (fun r => v (pull ρ r)) :=
  data_rebase p ρ (fun i => i)

def raiseIndex (ρ : Index n m) : Index (n+2) (m+2) :=
  Fin.cases (some 0) (Fin.cases (some 1) (fun j => older (ρ j)))

theorem pull_more (ρ : Index n m) (r : Row D m) (i) :
    pull (raiseIndex ρ) (more r i) = more (pull ρ r) i := by
  unfold pull more
  congr 1
  funext j
  rcases j with _|j
  · rfl
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact bind_older r.slots i (ρ j)

theorem pure_box (d : Nat) : Pure (Box d) := by
  induction d with
  | zero => exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  | succ _ h => exact ⟨⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,h⟩

theorem allowed_token (B : Board (Fin d)) (j : Name n) :
    Allows B (Box d) (fun r => token r.mode (r.slots j)) := by
  refine ⟨fun _ => token_closed _ _,?_⟩
  intro m ρ I
  exact view_good (I := I) (token_view B (point ρ j))

end Matching.Adversary.Arena.Code

/-! Closing the numerical proof under both control operations.
All hypotheses of the abstract control interface are now discharged. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

variable {B : Board (Fin d)} {s t : Terms d n} {u : Results d (n+2)}

theorem response_good {r : Results d n} (I : Type) (p : Response B r) :
    Probe.Good (Gate B) (I := I) A (fun z _ => answer (r z.1)) :=
  view_good (d := 1) (I := I) p

theorem allowed_stop (T : Triple (Fin d)) (p : Term (language B) (Box d) s) :
    Allows B A (fun r => done B r.mode (r.slots none) (s r)) := by
  have l (r : Row (Fin d) n) := done_closed B r.mode (r.slots none) (s := s r) (term_closed (basis B) p r)
  refine ⟨l,?_⟩
  intro m ρ I
  have q := term_view (basis B) (term_pull p ρ)
  have x := response_good I (stop_view T q)
  change Probe.Good (Gate B) (I := I) A
    (fun z _ => answer (stopRaw B z.1.mode (s (pull ρ z.1))))
  exact x

theorem allowed_step (P : Palette (Fin d)) (a : Act)
    (p : Term (language B) (Box d) s) (q : Term (language B) (Box d) t)
    (h : Term (language B) A u) :
    Allows B A (fun r => join B P r.mode (r.slots none) a (s r) (t r) (fun i => u (more r i))) := by
  constructor
  · intro r
    exact join_closed B P _ _ _ (term_closed (basis B) p r) (term_closed (basis B) q r)
      (fun _ => term_closed (basis B) h _)
  intro m ρ I
  have b := term_view (basis B) (term_pull p ρ)
  have c := term_view (basis B) (term_pull q ρ)
  have y := term_view (d := 1) (basis B) (term_pull h (raiseIndex ρ))
  unfold join
  have v := response_good I (step_view P a b c y)
  simp only [pull_more] at v
  exact v

theorem valid (B : Board (Fin d)) (P : Palette (Fin d)) :
    Valid (language B) (engine B P) where
  pure := pure_box d
  token := allowed_token B
  done := allowed_stop P.triple
  join := fun p q h a => allowed_step P a p q h

end Matching.Adversary.Arena.Code

/-! Observations at the counter. First rule out failure and zero
with just KILL, then recover exactly the three sorts of wire tests. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

def readAt (x : Level) : Model Obs := fun v => v (count x.num) Powers.up (some 0)

def Accepted (B : Board (Fin d)) (P : Palette (Fin d)) (z : Tm [] (Goal (Box d))) :=
  ∀ i ∈ trials B P,
    execute (engine B P) (eval dark nil z) i.row (readAt i.input) = some i.goal.num

theorem read_exact {u : Model C} (c : closed C u)
    (h : u Powers.up (some 0) = some n) : u = count n := by
  obtain ⟨t,rfl⟩ := c
  have p : Conv t (numeral n) := Powers.recognize.mp h
  exact (p.semantic dark nil).trans (eval_n _ _)

theorem read_level {x y : Level} {f : Wire} {v : Model A} (h : Acts f v) (k : y.num < 3) :
    readAt x v = some y.num ↔ f x = y := by
  have q := h (number x)
  rw [grade_number] at q
  constructor
  · intro a
    obtain ⟨i,b,c⟩ := q
    have e : v (count x.num) = count i.val := b
    unfold readAt at a
    erw [e,read_count] at a
    have l : i.val = y.num := Option.some.inj a
    exact c.symm.trans ((congrArg Level.of l).trans y.onto)
  · intro a
    rw [a] at q
    have e : v (count x.num) = count y.num := q.small k
    unfold readAt
    erw [e,read_count]

theorem read_pass (p : ∀ r, Acts (f r) (v r)) :
    (∀ j ∈ trials B P, readAt j.input (v j.row) = some j.goal.num) ↔ Pass B (request B) f := by
  rw [all_trials]
  constructor
  · rintro ⟨k,h,l⟩
    refine ⟨fun {r} e => ?_,fun {r} e => ?_,?_⟩
    · exact ⟨(read_level (x := one) (y := one) (p r) (by decide)).mp (h _ e).1,
        (read_level (x := two) (y := two) (p r) (by decide)).mp (h _ e).2⟩
    · exact (read_level (x := one) (y := one) (p r) (by decide)).mp (l _ e)
    · exact (read_level (x := two) (y := one) (p _) (by decide)).mp k
  · intro h
    refine ⟨(read_level (x := two) (y := one) (p _) (by decide)).mpr h.close,?_,?_⟩
    · exact fun r e => ⟨(read_level (x := one) (y := one) (p r) (by decide)).mpr (h.yes e).1,
        (read_level (x := two) (y := two) (p r) (by decide)).mpr (h.yes e).2⟩
    · exact fun r e => (read_level (x := one) (y := one) (p r) (by decide)).mpr (h.no e)

theorem nonzero (p : Term (language B) A v) (h : readAt two (v (kill B)) = some 1) :
    ∃ f, Gate B f ∧ ∀ r, Acts (f r) (v r) := by
  have c := term_closed (basis B) p (kill B)
  have l : v (kill B) (count 2) = count 1 :=
    read_exact (realizes.app c (count_closed _)) h
  have a : ValueAt (d := 1) v (kill B) (fun _ => number two) = count 1 := l
  rcases term_view (d := 1) (basis B) p with bad|zero|⟨f,k,t⟩
  · have j := bad (kill B) (fun _ => number two) (some 0)
    erw [a,id_count] at j
    cases j
  · have j := (zero (kill B) (fun _ => number two)).symm.trans a
    have b := congrFun (congrFun j Powers.up) (some 0)
    cases b
  · exact extract_gate k t

end Matching.Adversary.Arena.Code

/-! Both directions of the semantic reduction. The reverse direction
takes exactly the control classification as its remaining premise. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

theorem win_accepted (p : Plan 1)
    (h : ∀ b, plays (B.game b) p (start B b)) :
    Accepted B P (witness (Box d) p) := by
  have q : Pass B (request B) (wire B P p) := by
    apply play_pass
    intro i x k
    unfold request at k
    subst x
    exact h i
  have r := (read_pass (P := P) (interpret_acts B P p)).mpr q
  intro j k
  rw [run_witness]
  exact r j k

theorem accept_win (control : Extracts (language B) (engine B P) z) (h : Accepted B P z) :
    common B := by
  rcases control with bad|⟨u,p,q⟩
  · have e := h ⟨kill B,two,one⟩ (List.mem_cons_self)
    rw [bad] at e
    cases e
  · have a : ∀ j ∈ trials B P, readAt j.input (u j.row) = some j.goal.num :=
      fun j k => (q j.row _).symm.trans (h j k)
    obtain ⟨w,g,r⟩ := nonzero p (a ⟨kill B,two,one⟩ List.mem_cons_self)
    exact (winning_iff B).mp (g.force _ ((read_pass r).mp a))

end Matching.Adversary.Arena.Code
