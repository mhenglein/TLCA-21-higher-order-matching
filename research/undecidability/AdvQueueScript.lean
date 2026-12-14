import AdvColourChoice

/-! # An earlier proof for restricted scripts -/

/-! A straight-line script. A write binds a fresh register. A read
may compute its argument by any typed term over the registers in scope.
This is a restriction on witnesses, separate from ordinary matching. -/
namespace Matching.Adversary.Queue

open Trim
open Colours (P Profile Scope context value)

abbrev Result (S : Ty) := S ⇒ A
abbrev ReadOp (S : Ty) := P ⇒ Result S ⇒ Result S
abbrev WriteOp (S : Ty) := (P ⇒ Result S) ⇒ Result S
abbrev Params (S : Ty) := [Result S,ReadOp S,WriteOp S,WriteOp S]
abbrev X (S : Ty) := Interpolation.domains (Params S) (Result S)

inductive Script : Nat → Type where
  | stop {n} : Script n
  | write {n} (b : Bool) (w : Script (n+1)) : Script n
  | read {n} (t : Tm (Scope n) P) (w : Script n) : Script n

variable {n : Nat} {Γ : Ctx} {a S : Ty}

def front : {n : Nat} → Ren (Scope n) (context n Γ)
  | _+1, _, .vz => .vz
  | n+1, _, .vs i => .vs (front (n := n) i)

def back : (n : Nat) → Ren Γ (context n Γ)
  | 0, _, i => i
  | n+1, _, i => .vs (back n i)

def writer (S : Ty) : Bool → Var (Params S) (WriteOp S)
  | false => .vs (.vs .vz)
  | true => .vs (.vs (.vs .vz))

def render (S : Ty) : {n : Nat} → Script n → Tm (context n (Params S)) (Result S)
  | n, .stop => .var (back n .vz)
  | n, .write b w => .app (.var (back n (writer S b))) (.lam (render S w))
  | n, .read t w => .app (.app (.var (back n (.vs .vz))) (ren front t)) (render S w)

def program (S : Ty) (w : Script 0) : Tm [] (X S) :=
  Interpolation.close (Γ := Params S) (render S w)

structure Ops (S : Ty) where
  stop : Tm [] (Result S)
  take : Tm [] (ReadOp S)
  put : Bool → Tm [] (WriteOp S)

def params (g : Ops S) : Sub (Params S) [] :=
  push g.stop (push g.take (push (g.put false) (push (g.put true) empty)))

def supply (g : Ops S) (x : Profile n) : Sub (context n (Params S)) [] :=
  Colours.feed (fun i => Colours.code (x i)) (params g)

def run (g : Ops S) (w : Script n) (x : Profile n) := sub (supply g x) (render S w)

theorem front_row (g : Ops S) (x : Profile n) (i : Var (Scope n) a) :
    supply g x (front i) = Colours.row x i := by
  induction n with
  | zero => cases i
  | succ n ih =>
    cases i with
    | vz => rfl
    | vs i => exact ih (fun j => x j.succ) i

theorem back_row (g : Ops S) (x : Profile n) (i : Var (Params S) a) :
    supply g x (back n i) = params g i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (fun j => x j.succ)

theorem run_stop (g : Ops S) (x : Profile n) : run g .stop x = g.stop :=
  back_row g x .vz

theorem run_read (g : Ops S) (x : Profile n) (t : Tm (Scope n) P) (w : Script n) :
    run g (.read t w) x = .app (.app g.take (value t x)) (run g w x) := by
  unfold run
  erw [render,sub,sub,sub,back_row,sub_ren]
  have h : (fun {a} (i : Var (Scope n) a) => supply g x (front i)) = @Colours.row n x := by
    funext _ i
    exact front_row g x i
  rw [h]
  rfl

def callback (g : Ops S) (x : Profile n) (w : Script (n+1)) : Tm [] (P ⇒ Result S) :=
  sub (supply g x) (.lam (render S w))

theorem run_write (g : Ops S) (x : Profile n) (b : Bool) (w : Script (n+1)) :
    run g (.write b w) x = .app (g.put b) (callback g x w) := by
  unfold run
  erw [render,sub,sub,back_row]
  cases b <;> rfl

theorem enter (g : Ops S) (x : Profile n) (m : Colours.Mask) (w : Script (n+1)) :
    Conv (.app (callback g x w) (Colours.code m)) (run g w (extendBy m x)) :=
  Branch.lam_row (supply g x) (render S w) _

def invoke (g : Ops S) (v : Tm Γ (X S)) : Tm Γ (Result S) :=
  .app (sub empty (Interpolation.pack (Result S) (params g))) v

theorem initial (g : Ops S) (w : Script 0) :
    Conv (invoke g (program S w)) (run g w Fin.elim0) := by
  rw [invoke,empty_unique empty vars,sub_id]
  exact Interpolation.unpack (Γ := Params S) (render S w) (params g)

theorem invoke_sub (g : Ops S) (v : Tm Γ (X S)) (σ : Sub Γ []) :
    sub σ (invoke g v) = invoke g (sub σ v) := by
  rw [invoke,sub,Powers.closed_sub,invoke,empty_unique empty vars,sub_id]

end Matching.Adversary.Queue

/-! In a test interpretation, the state is fixed. Every write tests
each possible supply, and every read checks its argument before
passing control to the rest of the script. -/
namespace Matching.Adversary.Queue

open Trim
open Colours (P Host Judge Profile Scope Trial thenDo fan tests meets Checked)
open Powers (fixes)

variable {Γ : Ctx} {n : Nat} {S : Ty}

def readTrial (S : Ty) : Tm Γ (S ⇒ Judge ⇒ ReadOp S) :=
  .lam (.lam (.lam (.lam (.lam (thenDo
    (.app (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz))))
    (.app (.var (.vs .vz)) (.var (.vs (.vs (.vs (.vs .vz)))))))))))

def enterTrial (S : Ty) : Tm Γ (S ⇒ (P ⇒ Result S) ⇒ Judge) :=
  .lam (.lam (.lam (.app (.app (.var (.vs .vz)) (.var .vz)) (.var (.vs (.vs .vz))))))

def writeTrial (S : Ty) : Tm Γ (S ⇒ Host ⇒ WriteOp S) :=
  .lam (.lam (.lam (.lam (.app (.var (.vs (.vs .vz)))
    (.app (.app (enterTrial S) (.var (.vs (.vs (.vs .vz))))) (.var (.vs .vz)))))))

def trial (z : Tm [] S) (r : Trial) : Ops S :=
  ⟨.lam I,.app (.app (readTrial S) z) r.look,fun _ => .app (.app (writeTrial S) z) (fan r.masks)⟩

def accepts (r : Trial) : {n : Nat} → Script n → Profile n → Prop
  | _, .stop, _ => True
  | _, .read t w, x => fixes (.app r.look (Colours.value t x)) ∧ accepts r w x
  | _, .write _ w, x => ∀ m ∈ r.masks, accepts r w (extendBy m x)

theorem step_read (z : Tm [] S) (r : Trial) (t : Tm [] P) (v : Tm [] (Result S)) :
    Conv (.app (.app (.app (trial z r).take t) v) z)
      (thenDo (.app r.look t) (.app v z)) := by
  apply by_eval
  intro e
  rfl

theorem step_write (z : Tm [] S) (r : Trial) (b : Bool) (k : Tm [] (P ⇒ Result S)) :
    Conv (.app (.app ((trial z r).put b) k) z)
      (.app (fan r.masks) (.app (.app (enterTrial S) z) k)) := by
  apply by_eval
  intro e
  rfl

theorem step_enter (z : Tm [] S) (k : Tm [] (P ⇒ Result S)) (t : Tm [] P) :
    Conv (.app (.app (.app (enterTrial S) z) k) t) (.app (.app k t) z) := by
  apply by_eval
  intro e
  rfl

theorem test_run (z : Tm [] S) (r : Trial) (w : Script n) (x : Profile n) :
    fixes (.app (run (trial z r) w x) z) ↔ accepts r w x := by
  induction w with
  | stop =>
    rw [run_stop,accepts]
    exact ⟨fun _ => trivial,fun _ =>
      ⟨by apply by_eval; intro e; rfl,by apply by_eval; intro e; rfl⟩⟩
  | read t w ih =>
    rw [run_read,Colours.respects (step_read _ _ _ _),Colours.serial_test,ih,accepts]
  | write b w ih =>
    rw [run_write,Colours.respects (step_write _ _ _ _),Colours.fan_test,accepts]
    apply forall_congr'
    intro m
    apply forall_congr'
    intro _
    rw [Colours.respects (step_enter _ _ _),
      Colours.respects (Conv.app (enter _ _ _ _) (.refl _)),ih]

def healthy : {n : Nat} → Script n → Prop
  | _, .stop => True
  | _, .read t w => Checked t ∧ healthy w
  | _, .write _ w => healthy w

def passes (r : Trial) (w : Script n) :=
  ∀ x : Profile n, (∀ i, x i ∈ r.masks) → accepts r w x

theorem pass_read (r : Trial) (t : Tm (Scope n) P) (w : Script n) :
    passes r (.read t w) ↔ meets t r ∧ passes r w := by
  exact ⟨fun h => ⟨fun x p => (h x p).1,fun x p => (h x p).2⟩,
    fun ⟨a,b⟩ x p => ⟨a x p,b x p⟩⟩

theorem pass_write (r : Trial) (b : Bool) (w : Script (n+1)) :
    passes r (.write b w) ↔ passes r w := by
  constructor
  · intro h x p
    have k := h (fun i => x i.succ) (fun i => p i.succ) (x 0) (p 0)
    rwa [extend_tail] at k
  · intro h x p m u
    apply h
    intro i
    cases i using Fin.cases with
    | zero => exact u
    | succ i => exact p _

theorem all_trials (w : Script n) : (∀ r ∈ tests, passes r w) ↔ healthy w := by
  induction w with
  | stop => exact ⟨fun _ => trivial,fun _ _ _ _ _ => trivial⟩
  | write b w ih => simp only [pass_write,ih,healthy]
  | read t w ih =>
    rw [healthy,← Colours.checked_iff,← ih]
    constructor
    · intro p
      exact ⟨fun r m => ((pass_read r t w).mp (p r m)).1,
        fun r m => ((pass_read r t w).mp (p r m)).2⟩
    · rintro ⟨a,b⟩ r m
      exact (pass_read r t w).mpr ⟨a r m,b r m⟩

theorem test_program (z : Tm [] S) (r : Trial) (w : Script 0) :
    fixes (.app (invoke (trial z r) (program S w)) z) ↔ passes r w := by
  rw [Colours.respects (Conv.app (initial _ _) (.refl _)),test_run]
  constructor
  · intro p x _
    have e : x = Fin.elim0 := by funext i; exact Fin.elim0 i
    rwa [e]
  · exact fun h => h _ (fun i => Fin.elim0 i)

end Matching.Adversary.Queue

/-! Seven fixed interpretations, whatever the length of the script.
Optional additional observations use the same candidate. -/
namespace Matching.Adversary.Queue

open Trim
open Colours (tests Trial thenDo)
open Powers (fixes)

variable {S : Ty} {Γ : Ctx}

abbrev Test (S : Ty) := Tm [] (X S ⇒ A)

def test (z : Tm [] S) (r : Trial) : Test S :=
  .lam (.app (invoke (trial z r) (.var .vz)) (sub empty z))

theorem invokes (z : Tm [] S) (r : Trial) (v : Tm [] (X S)) :
    Conv (.app (test z r) v) (.app (invoke (trial z r) v) z) := by
  apply (Conv.beta _ _).trans
  rw [sub,invoke_sub,Powers.closed_sub]
  exact .refl _

def collect (v : Tm Γ (X S)) : List (Test S) → Tm Γ A
  | [] => I
  | p :: ps => thenDo (.app (sub empty p) v) (collect v ps)

theorem collect_sub (v : Tm Γ (X S)) (σ : Sub Γ []) (ps : List (Test S)) :
    sub σ (collect v ps) = collect (sub σ v) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change thenDo (.app (sub σ (sub empty p)) (sub σ v)) (sub σ (collect v ps)) = _
    rw [Powers.closed_sub,ih,collect,empty_unique empty vars,sub_id]

theorem collect_fixes (v : Tm [] (X S)) (ps : List (Test S)) :
    fixes (collect v ps) ↔ ∀ p ∈ ps, fixes (.app p v) := by
  induction ps with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => ⟨conv_iff.mpr rfl,conv_iff.mpr rfl⟩⟩
  | cons p ps ih =>
    rw [collect,Colours.serial_test,ih,List.forall_mem_cons,empty_unique empty vars,sub_id]

def wrap (v : Tm Γ A) : Tm Γ o := consTest (.app v one) (consTest (.app v two) (.con 0))

def problem (z : Tm [] S) (extra : List (Test S)) : Problem :=
  ⟨[X S],o,wrap (collect (.var .vz) (tests.map (test z) ++ extra)),Powers.pair⟩

def solves (z : Tm [] S) (extra : List (Test S)) (v : Tm [] (X S)) :=
  Solves (problem z extra) (push v empty)

theorem packed (z : Tm [] S) (extra : List (Test S)) (v : Tm [] (X S)) :
    solves z extra v ↔ (∀ r ∈ tests, fixes (.app (invoke (trial z r) v) z)) ∧
      ∀ p ∈ extra, fixes (.app p v) := by
  let ps := tests.map (test z) ++ extra
  change Conv (wrap (sub (push v empty) (collect (.var .vz) ps))) Powers.pair ↔ _
  rw [collect_sub,sub,push,wrap,Powers.pair,cons_eq,cons_eq]
  have k (t : Tm [] A) :
      (Conv (.app t one) one ∧ Conv (.app t two) two ∧
        Conv (Tm.con (Γ := []) (a := o) 0) (.con 0)) ↔ fixes t :=
    ⟨fun ⟨a,b,_⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,b,.refl _⟩⟩
  rw [k,collect_fixes]
  unfold ps
  rw [List.forall_mem_append,List.forall_mem_map]
  exact and_congr (forall_congr' fun r => forall_congr' fun _ =>
    Colours.respects (invokes _ _ _)) Iff.rfl

theorem verify (z : Tm [] S) (extra : List (Test S)) (w : Script 0) :
    solves z extra (program S w) ↔ healthy w ∧ ∀ p ∈ extra, fixes (.app p (program S w)) := by
  rw [packed]
  simp only [test_program,all_trials]

theorem fixed_iff (z : Tm [] S) (w : Script 0) :
    solves z [] (program S w) ↔ healthy w := by
  rw [verify]
  exact ⟨And.left,fun h => ⟨h,fun _ m => nomatch m⟩⟩

theorem impossible (t : Tm (Colours.Scope 0) Colours.P) (w : Script 0) (z : Tm [] S) :
    ¬ solves z [] (program S (.read t w)) := by
  intro h
  obtain ⟨j,_⟩ := Colours.choose_input t ((fixed_iff _ _).mp h).1
  exact Fin.elim0 j

end Matching.Adversary.Queue

/-! The same straight-line plan is used in every interpretation.
In particular, there is no conditional jump on a colour. -/
namespace Matching.Adversary.Queue

open Colours (P Hue Pattern Checked Picks)

inductive Represents : {n : Nat} → Script n → Plan n → Prop where
  | stop {n} : Represents (n := n) .stop .stop
  | write {n} {w : Script (n+1)} {p : Plan (n+1)} (b : Bool) :
      Represents w p → Represents (.write b w) (.write b p)
  | read {n} {w : Script n} {p : Plan n} {t : Tm (Colours.Scope n) P} {j : Fin n} :
      Checked t → Picks t j → Represents w p → Represents (.read t w) (.read j p)

variable {n : Nat}

def literal : {n : Nat} → Plan n → Script n
  | _, .stop => .stop
  | _, .read j w => .read (.var (Colours.slot j)) (literal w)
  | _, .write b w => .write b (literal w)

theorem realizes (p : Plan n) : Represents (literal p) p := by
  induction p with
  | stop => exact .stop
  | write b _ ih => exact .write b ih
  | read j _ ih =>
    apply Represents.read (Colours.works j) _ ih
    intro u
    rw [Colours.slot_read]
    exact Colours.singleton (u j)

theorem valid {w : Script n} {p : Plan n} (r : Represents w p) : healthy w := by
  induction r with
  | stop => trivial
  | write _ _ ih => exact ih
  | read h _ _ ih => exact ⟨h,ih⟩

theorem extract (w : Script n) (h : healthy w) : ∃ p, Represents w p := by
  induction w with
  | stop => exact ⟨_,.stop⟩
  | write b _ ih =>
    obtain ⟨p,q⟩ := ih h
    exact ⟨_,.write b q⟩
  | read t _ ih =>
    obtain ⟨j,r⟩ := Colours.choose_input t h.1
    obtain ⟨p,q⟩ := ih h.2
    exact ⟨_,.read h.1 r q⟩

end Matching.Adversary.Queue
