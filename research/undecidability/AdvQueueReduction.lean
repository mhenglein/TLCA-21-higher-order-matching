import AdvQueueScript
import AdvBareWitness

/-! # The restricted queue equation and a counterexample -/

/-! Table lookup at arbitrary arity. The finite states are represented
by ordinary simply typed projections. -/
namespace Matching.Adversary.Queue

open Trim
open Powers (vector)
open Interpolation (domains feed close)

abbrev State (N : Nat) := domains (vector N) C

variable {Γ Δ : Ctx} {N : Nat} {α : Type}

def port : {N : Nat} → Fin N → Var (vector N) C
  | N+1,i => Fin.cases .vz (fun j => .vs (port (N := N) j)) i

def atState (i : Fin N) : Tm [] (State N) :=
  close (Tm.var (port i))

def putC : {N : Nat} → (Fin N → Tm Γ C) → Sub (vector N) Γ
  | 0,_ => empty
  | N+1,f => push (f 0) (putC (N := N) (fun i => f i.succ))

theorem putC_port (f : Fin N → Tm Γ C) (i : Fin N) : putC f (port i) = f i := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => f j.succ) i

theorem putC_sub (f : Fin N → Tm Γ C) (σ : Sub Γ Δ) {a : Ty} (j : Var (vector N) a) :
    sub σ (putC f j) = putC (fun i => sub σ (f i)) j := by
  induction N with
  | zero => cases j
  | succ n ih =>
    cases j with
    | vz => rfl
    | vs j => exact ih (fun i => f i.succ) j

def dispatch (s : Tm Γ (State N)) (f : Fin N → Tm Γ C) : Tm Γ C :=
  feed (putC f) s

theorem dispatch_sub (s : Tm Γ (State N)) (f : Fin N → Tm Γ C) (σ : Sub Γ Δ) :
    sub σ (dispatch s f) = dispatch (sub σ s) (fun i => sub σ (f i)) := by
  unfold dispatch
  rw [Interpolation.feed_sub]
  have k : (fun {a} (j : Var (vector N) a) => sub σ (putC f j)) =
      @putC Δ N (fun i => sub σ (f i)) := by funext _ j; exact putC_sub f σ j
  rw [k]

theorem dispatch_at (i : Fin N) (f : Fin N → Tm [] C) :
    Conv (dispatch (atState i) f) (f i) := by
  apply (Interpolation.feed_close (.var (port i)) (putC f)).trans
  rw [sub,putC_port]
  exact .refl _

def table (r : Representation α N) (s : Tm Γ (State N)) (f : α → Tm Γ C) :=
  dispatch s (fun i => f (r.unpack i))

theorem table_at (r : Representation α N) (s : α) (f : α → Tm Γ C) (σ : Sub Γ [])
    (t : Tm Γ (State N)) (e : sub σ t = atState (r.pack s)) :
    Conv (sub σ (table r t f)) (sub σ (f s)) := by
  unfold table
  rw [dispatch_sub,e]
  apply (dispatch_at _ _).trans
  rw [r.left]
  exact .refl _

end Matching.Adversary.Queue

/-! Properties of positive numerals needed to play the two games. -/
namespace Matching.Adversary.Queue

open Trim
open Branch (positiveC)
open Powers (numeral join observe offset up dark nil)
open Colours (Hue call P selects)

theorem positive_congr {s t : Tm [] C} (h : Conv s t) (p : positiveC t) : positiveC s := by
  obtain ⟨n,k⟩ := p
  exact ⟨n,h.trans k⟩

theorem apply_triple {t : Tm [] P} {i : Hue} (h : selects t i)
    (x : Hue → Tm [] C) (p : ∀ j, positiveC (x j)) : Conv (call t x) (x i) := by
  let f (j) := Classical.choose (p j)
  have e (j) : Conv (x j) (numeral (f j + 1)) := Classical.choose_spec (p j)
  apply (Conv.app (Conv.app (Conv.app (.refl t) (e 0)) (e 1)) (e 2)).trans
  exact (h f).trans (e i).symm

theorem join_number (n m : Nat) :
    Conv (join (numeral n) (numeral m)) (numeral (n*m)) (Γ := []) := by
  apply Powers.recognize.mp
  change eval dark nil (numeral n) (eval dark nil (numeral m) up) (some 0) = _
  have a : up = offset 1 := by
    funext v
    cases v <;> simp [up,offset,Nat.add_comm]
  have b : eval dark nil (numeral m) up = offset m := by
    funext v
    erw [Powers.eval_numeral,a,Powers.offset_power,Nat.mul_one]
  erw [b,Powers.eval_numeral,Powers.offset_power]
  simp [offset]
  rfl

theorem join_positive {s t : Tm [] C} (x : positiveC s) (y : positiveC t) :
    positiveC (join s t) := by
  obtain ⟨n,a⟩ := x
  obtain ⟨m,b⟩ := y
  have h := (Conv.app (Conv.app (Conv.refl Powers.mult) a) b).trans (join_number _ _)
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m)))
  rw [e] at h
  exact ⟨k,h⟩

def reports (t : Tm [] C) (p : Prop) := positiveC t ∧ (Conv t one ↔ p)

theorem reports_eq {t v : Tm [] C} (h : Conv t v) (p : Prop) :
    reports t p ↔ reports v p := by
  have e : Conv t one ↔ Conv v one := ⟨fun x => h.symm.trans x,fun x => h.trans x⟩
  exact and_congr ⟨positive_congr h.symm,positive_congr h⟩ (iff_congr e Iff.rfl)

theorem reports_join {s t : Tm [] C} {p q : Prop} (x : reports s p) (y : reports t q) :
    reports (join s t) (p ∧ q) :=
  ⟨join_positive x.1 y.1,(Powers.join_one _ _).trans (and_congr x.2 y.2)⟩

theorem reports_scale (b : Bool) : reports (scale (!b)) (b = true) := by
  cases b with
  | false => exact ⟨⟨1,.refl _⟩,⟨fun h => (nomatch h.same_nf),fun h => (nomatch h)⟩⟩
  | true => exact ⟨⟨0,.refl _⟩,⟨fun _ => rfl,fun _ => .refl _⟩⟩

end Matching.Adversary.Queue

/-! The write interpretation branches into both possible supplies.
A read uses the three successor computations as its three arguments. -/
namespace Matching.Adversary.Queue

open Trim
open Powers (closed_sub join)
open Colours (Hue P singleM call)

variable {α : Type} {N : Nat} {Γ : Ctx} (r : Representation α N) (g : Game α)

def resume (k : Tm Γ (Result (State N))) (s : α) (x : Tm Γ C) :=
  Tm.app (.app k (sub empty (atState (r.pack s)))) x

def send (k : Tm Γ (P ⇒ Result (State N))) (e : Hue × α) (x : Tm Γ C) :=
  resume r (.app k (sub empty (Colours.code (singleM e.1)))) e.2 x

def finish : Tm [] (Result (State N)) :=
  .lam (.lam (table r (.var (.vs .vz)) (fun s => sub empty (scale (!g.ok s)))))

def receive : Tm [] (ReadOp (State N)) :=
  .lam (.lam (.lam (.lam (table r (.var (.vs .vz)) (fun s =>
    call (.var (.vs (.vs (.vs .vz)))) (fun i =>
      resume r (.var (.vs (.vs .vz))) (g.get s i) (.var .vz)))))))

def branch (b : Bool) : Tm [] (WriteOp (State N)) :=
  .lam (.lam (.lam (table r (.var (.vs .vz)) (fun s => join
    (send r (.var (.vs (.vs .vz))) (g.put s b false) (.var .vz))
    (send r (.var (.vs (.vs .vz))) (g.put s b true) (.var .vz))))))

def actions : Ops (State N) := ⟨finish r g,receive r g,branch r g⟩

def move (k : Tm [] (Result (State N))) (s : α) (x : Tm [] C) :=
  Tm.app (.app k (atState (r.pack s))) x

def play (k : Tm [] (P ⇒ Result (State N))) (e : Hue × α) (x : Tm [] C) :=
  move r (.app k (Colours.code (singleM e.1))) e.2 x

theorem resume_sub (k : Tm Γ (Result (State N))) (s : α) (x : Tm Γ C) (σ : Sub Γ []) :
    sub σ (resume r k s x) = move r (sub σ k) s (sub σ x) := by
  rw [resume,sub,sub,closed_sub]
  rfl

theorem send_sub (k : Tm Γ (P ⇒ Result (State N))) (e : Hue × α) (x : Tm Γ C)
    (σ : Sub Γ []) : sub σ (send r k e x) = play r (sub σ k) e (sub σ x) := by
  rw [send,resume_sub,sub,closed_sub]
  rfl

theorem finish_eq (s : α) (x : Tm [] C) :
    Conv (move r (finish r g) s x) (scale (!g.ok s)) := by
  apply (Conv.app (Conv.beta _ _) (.refl x)).trans
  apply (Branch.lam_row _ _ _).trans
  apply (table_at _ s _ _ _ rfl).trans
  rw [closed_sub]
  exact .refl _

theorem receive_eq (t : Tm [] P) (k : Tm [] (Result (State N))) (s : α) (x : Tm [] C) :
    Conv (move r (.app (.app (receive r g) t) k) s x)
      (call t (fun i => move r k (g.get s i) x)) := by
  apply (Conv.app (Conv.app (Conv.app (Conv.beta _ _) (.refl k)) (.refl _)) (.refl x)).trans
  apply (Conv.app (Conv.app (Branch.lam_row _ _ _) (.refl _)) (.refl _)).trans
  apply (Conv.app (Branch.lam_row _ _ _) (.refl _)).trans
  apply (Branch.lam_row _ _ _).trans
  apply (table_at _ s _ _ _ rfl).trans
  rw [call,sub,sub,sub,resume_sub,resume_sub,resume_sub]
  exact .refl _

theorem branch_eq (b : Bool) (k : Tm [] (P ⇒ Result (State N))) (s : α) (x : Tm [] C) :
    Conv (move r (.app (branch r g b) k) s x)
      (join (play r k (g.put s b false) x) (play r k (g.put s b true) x)) := by
  apply (Conv.app (Conv.app (Conv.beta _ _) (.refl _)) (.refl x)).trans
  apply (Conv.app (Branch.lam_row _ _ _) (.refl _)).trans
  apply (Branch.lam_row _ _ _).trans
  apply (table_at _ s _ _ _ rfl).trans
  rw [join,sub,sub,send_sub,send_sub]
  exact .refl _

end Matching.Adversary.Queue

/-! Exact evaluation on each script. Every result along the computation
is a positive numeral. This is why the read projection law applies. -/
namespace Matching.Adversary.Queue

open Trim
open Powers (join fixes)
open Colours (P Hue Pattern singleM plain)

variable {n N : Nat} {α : Type} (r : Representation α N) (g : Game α)

theorem supply_eq (i : Hue) (u : Pattern n) :
    extendBy (singleM i) (plain u) = plain (extendBy i u) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem move_congr {k l : Tm [] (Result (State N))}
    (h : Conv k l) (s : α) (x : Tm [] C) : Conv (move r k s x) (move r l s x) :=
  .app (.app h (.refl _)) (.refl _)

theorem play_run (w : Script (n+1)) (u : Pattern n) (e : Hue × α) (x : Tm [] C) :
    Conv (play r (callback (actions r g) (plain u) w) e x)
      (move r (run (actions r g) w (plain (extendBy e.1 u))) e.2 x) := by
  rw [← supply_eq]
  exact move_congr r (enter _ _ _ _) _ _

theorem reports_both {l : Bool → Tm [] C} {p : Bool → Prop}
    (h : ∀ d, reports (l d) (p d)) : reports (join (l false) (l true)) (∀ d, p d) := by
  obtain ⟨a,b⟩ := reports_join (h false) (h true)
  exact ⟨a,b.trans ⟨fun ⟨f,t⟩ d => by cases d <;> assumption,fun v => ⟨v false,v true⟩⟩⟩

theorem game_run {w : Script n} {p : Plan n} (rep : Represents w p)
    (s : α) (u : Pattern n) (x : Tm [] C) :
    reports (move r (run (actions r g) w (plain u)) s x) (wins g p s u) := by
  induction rep generalizing s with
  | stop =>
    erw [run_stop,wins,reports_eq (finish_eq r g s x)]
    exact reports_scale _
  | @read n w p t j _ k _ ih =>
    erw [run_read,wins,reports_eq (receive_eq r g _ _ _ _)]
    have h := apply_triple (k u) _ (fun i => (ih (g.get s i) u).1)
    rw [reports_eq h]
    exact ih _ _
  | @write n w p b _ ih =>
    erw [run_write,wins,reports_eq (branch_eq r g _ _ _ _)]
    apply reports_both (l := fun d =>
      play r (callback (actions r g) (plain u) w) (g.put s b d) x)
    intro d
    rw [reports_eq (play_run _ _ _ _ _ _)]
    exact ih _ _

def gameTest : Test (State N) :=
  .lam (.app Powers.mult (resume r (invoke (actions r g) (.var .vz)) g.start one))

theorem game_apply (v : Tm [] (X (State N))) :
    Conv (.app (gameTest r g) v)
      (.app Powers.mult (move r (invoke (actions r g) v) g.start one)) := by
  apply (Conv.beta _ _).trans
  rw [sub,resume_sub,invoke_sub]
  exact .refl _

theorem checks_one (t : Tm [] C) : fixes (.app Powers.mult t) ↔ Conv t one := by
  constructor
  · intro h
    exact ((Powers.join_one _ _).mp h.1).1
  · intro h
    have p (x : Tm [] C) : Conv (join t x) x := by
      apply (Conv.app (Conv.app (.refl _) h) (.refl _)).trans
      apply by_eval
      intro e
      rfl
    exact ⟨p _,p _⟩

theorem game_test {w : Script 0} {p : Plan 0} (rep : Represents w p) :
    fixes (.app (gameTest r g) (program (State N) w)) ↔ won g p := by
  rw [Colours.respects (game_apply _ _ _),checks_one]
  have h := game_run r g rep g.start Fin.elim0 one
  have e : plain (n := 0) Fin.elim0 = Fin.elim0 := by funext i; exact Fin.elim0 i
  rw [e] at h
  exact ((reports_eq (move_congr r (initial _ _) _ _) _).mpr h).2

end Matching.Adversary.Queue

/-! A single positive matching instance for each binary queue machine.
The witness condition is external to the equation. -/
namespace Matching.Adversary.Queue

open Trim
open Powers (fixes)

variable {m : Nat}

abbrev Q (m : Nat) := State (m+5)

def zeroState (m : Nat) : Tm [] (Q m) := atState ⟨0,by omega⟩

def games (M : Machine m) : List (Test (Q m)) :=
  [gameTest (fifoRep m) fifo,gameTest (dataRep M) (dataGame M)]

def matching (M : Machine m) := problem (zeroState m) (games M)

def admitsScript (M : Machine m) :=
  ∃ w : Script 0, Solves (matching M) (push (program (Q m) w) empty)

theorem plays {w : Script 0} {p : Plan 0} (rep : Represents w p) (M : Machine m) :
    Solves (matching M) (push (program (Q m) w) empty) ↔ won fifo p ∧ won (dataGame M) p := by
  rw [show Solves (matching M) _ = solves (zeroState m) (games M) (program (Q m) w) from rfl,
    verify, games, List.forall_mem_cons, List.forall_mem_cons,game_test _ _ rep,game_test _ _ rep]
  exact ⟨fun ⟨_,a,b,_⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨valid rep,a,b,fun _ h => nomatch h⟩⟩

/-- Both directions allow arbitrary read arguments over the registers.
A successful run always admits a literal-register witness as well. -/
theorem reduction (M : Machine m) : acceptsQueue M ↔ admitsScript M := by
  rw [commonPlan]
  constructor
  · rintro ⟨p,h,d⟩
    exact ⟨literal p,(plays (realizes p) M).mpr ⟨h,d⟩⟩
  · rintro ⟨w,h⟩
    have a := ((verify (zeroState m) (games M) w).mp h).1
    obtain ⟨p,k⟩ := extract _ a
    exact ⟨p,(plays k M).mp h⟩

end Matching.Adversary.Queue

/-! Without the witness restriction every constructed instance is
positive, including ones built from machines with no final state. -/
namespace Matching.Adversary.Queue

open Trim
variable {m N : Nat} {S : Ty}

def bypass (S : Ty) : Tm [] (X S) := .lam (.lam (.lam (.lam (.lam I))))

theorem ignores (g : Ops S) (s : Tm [] S) (x : Tm [] C) :
    Conv (.app (.app (invoke g (bypass S)) s) x) x := by
  apply by_eval
  intro e
  rfl

theorem bypassGame {α : Type} (r : Representation α N) (g : Game α) :
    Powers.fixes (.app (gameTest r g) (bypass _)) := by
  rw [Colours.respects (game_apply _ _ _),checks_one]
  exact ignores _ _ _

theorem every_machine (M : Machine m) :
    Solves (matching M) (push (bypass (Q m)) empty) := by
  apply (packed _ _ _).mpr
  constructor
  · exact fun r _ => ⟨ignores _ _ _,ignores _ _ _⟩
  · rw [games,List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨bypassGame _ _,bypassGame _ _,fun _ h => nomatch h⟩

def reject : Machine 1 := ⟨0,fun _ => false,fun s _ => s,fun s _ => s⟩

theorem no_run (s : Fin 1) (q : List Bool) : ¬ Runs reject s q := by
  intro h
  induction h with
  | stop e => exact Bool.false_ne_true e
  | put _ _ ih => exact ih
  | get _ ih => exact ih

theorem mismatch : ¬ admitsScript reject ∧ Solvable (matching reject) :=
  ⟨fun h => no_run _ _ ((reduction reject).mpr h),_,every_machine reject⟩

end Matching.Adversary.Queue

/-! Two writes followed by two reads. The monitored word is
put 0, put 1, get 0, get 1. State 5 is a rejecting sink. -/
namespace Matching.Adversary.Queue

def sample : Machine 6 where
  start := 0
  final s := s == 4
  put s b := if s == 0 && !b then 1 else if s == 1 && b then 2 else 5
  get s b := if s == 2 && !b then 3 else if s == 3 && b then 4 else 5

def pairPlan (i j : Fin 2) : Plan 0 :=
  .write false (.write true (.read i (.read j .stop)))

theorem sample_run : acceptsQueue sample := by
  apply Runs.put false
  apply Runs.put true
  apply Runs.get
  apply Runs.get
  exact Runs.stop rfl

theorem pair_order (i j : Fin 2) : won fifo (pairPlan i j) ↔ i = 1 ∧ j = 0 := by
  rw [← ordered_empty,pairPlan,ordered_write,ordered_write,ordered_read _ _ _ (by decide),
    ordered_read _ _ _ (by omega),ordered_stop _ (by omega)]
  omega

theorem sample_solution :
    Solves (matching sample) (push (program (Q 6) (literal (pairPlan 1 0))) empty) := by
  apply (plays (realizes _) sample).mpr
  refine ⟨(pair_order _ _).mpr ⟨rfl,rfl⟩,?_⟩
  intro _ _
  rfl

theorem reverse_fails :
    ¬ Solves (matching sample) (push (program (Q 6) (literal (pairPlan 0 1))) empty) := by
  rw [plays (realizes _) sample,pair_order]
  exact fun h => (by decide : (0 : Fin 2) ≠ 1) h.1.1

end Matching.Adversary.Queue

/-! The rejecting sink admitted an identity bypass in the restricted
construction. The new equation rejects every substitution. -/
namespace Matching.Adversary.Arena.Code

theorem rejection : ¬ Solvable (instanceOf Queue.reject) :=
  fun h => Queue.no_run _ _ ((reduction Queue.reject).mpr h)

theorem open_rejection : ¬ OpenSolvable (instanceOf Queue.reject) :=
  fun h => rejection ((Matching.open_iff _).mp h)

theorem fifo_success : Solvable (instanceOf Queue.sample) :=
  (reduction _).mp Queue.sample_run

theorem contrast : Solvable (Queue.matching Queue.reject) ∧ ¬ Solvable (instanceOf Queue.reject) :=
  ⟨Queue.mismatch.2,rejection⟩

end Matching.Adversary.Arena.Code
