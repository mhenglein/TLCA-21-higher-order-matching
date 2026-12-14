import AdvQueueScript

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
