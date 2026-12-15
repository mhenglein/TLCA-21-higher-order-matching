import AdvMarker
import AdvTraceWord

/-! # One head call with the original numeral as target

Use the second test from fixed_target/interpolation.md with f and x
bound by the equation. If no closed input works, every term preserves
avoidance of the answer n, even under arbitrarily many nested calls.
Only arguments represented by terms may enter this induction. -/

namespace Matching.Adversary.Avoid

open Trim (o U C)
open Powers (Counts Model dark black nil up numeral observe)
open Marker (Ask Subject plug)
open Numeral (run keep base outer)
variable {Γ : Ctx} {a T : Ty} {n : Nat}

def inputs (e : Trace.Ops) (d : Trace.Tape) : Assignment Counts [o,U] :=
  extend (a := o) (D := Counts) (d 0) (extend (a := U) (D := Counts) (e 0) nil)

def Named (a : Ty) (x : Model a) := ∃ t : Tm [o,U] a, eval dark base t = x

def Safe (n : Nat) : (a : Ty) → Model a → Prop
  | .atom _, x => x ≠ some n
  | .arr a b, f => ∀ x, Named a x → Safe n a x → Safe n b (f x)

theorem named (t : Tm Γ a) (e : Assignment Counts Γ)
    (h : ∀ {b} (j : Var Γ b), Named b (e j)) : Named a (eval dark e t) := by
  let σ : Sub Γ [o,U] := fun i => Classical.choose (h i)
  refine ⟨sub σ t,?_⟩
  rw [eval_sub]
  congr 1
  funext b i
  exact Classical.choose_spec (h i)

theorem rigid (n : Nat) (a : Ty) : Safe n a (black a) := by
  induction a with
  | atom => exact fun h => nomatch h
  | arr _ _ _ h => exact fun _ _ _ => h

theorem safe (t : Tm Γ a) (e : Assignment Counts Γ)
    (d : ∀ {b} (j : Var Γ b), Named b (e j))
    (h : ∀ {b} (j : Var Γ b), Safe n b (e j)) : Safe n a (eval dark e t) := by
  induction t with
  | var i => exact h i
  | con => exact rigid _ _
  | app _ x f k => exact f e d h _ (named x e d) (k e d h)
  | lam _ k =>
    intro x l p
    apply k (extend x e)
    · intro _ i
      cases i with
      | vz => exact l
      | vs i => exact d i
    · intro _ i
      cases i with
      | vz => exact p
      | vs i => exact h i

/-- Count the captured letters with the local step set to identity.
If the count is zero, changing all captured letters has no effect. -/
theorem letters (w : Trace.Word Empty) :
    ∃ k, Trace.use w Empty.elim (fun _ => up) id = Powers.offset k ∧
      (k = 0 → ∀ e e' g, Trace.use w Empty.elim e g = Trace.use w Empty.elim e' g) := by
  induction w with
  | empty => exact ⟨0,funext fun x => (Powers.offset_zero x).symm,fun _ _ _ _ => rfl⟩
  | letter j =>
    cases j with
    | zero => exact ⟨0,funext fun x => (Powers.offset_zero x).symm,fun _ _ _ _ => rfl⟩
    | succ j =>
      refine ⟨1,?_,by simp⟩
      change up = Powers.offset 1
      funext x
      cases x <;> simp [up,Powers.offset,Nat.add_comm]
  | gate j => cases j
  | seq a b l r =>
    obtain ⟨i,p,s⟩ := l
    obtain ⟨j,q,t⟩ := r
    refine ⟨i+j,?_,?_⟩
    · funext x
      unfold Trace.use at *
      rw [Trace.emit,p,q,Powers.offset_add]
    · intro z e e' g
      funext x
      unfold Trace.use at *
      rw [Trace.emit,Trace.emit,s (by omega) e e' g,t (by omega) e e' g]


def test (v : Model C) := v id (v up (some 0))

def shut : Sub [o,U] [] := push (.con 0) (push (.con 0) empty)

/-- A safe term passing the test keeps its own endpoint and uses
no captured letter. So we can close it by arbitrary rigid constants. -/
theorem close (t : Tm [o,U] C) (s : Safe n C (eval dark base t))
    (h : test (eval dark base t) = some n) : Conv (sub shut t) (numeral n) := by
  have b := s id ⟨.lam (.var .vz),rfl⟩ (fun _ _ d => d)
  have v : eval dark base t up (some 0) = some n := by
    apply Classical.byContradiction
    intro d
    exact b _ ⟨.app (.app t (.var (.vs .vz))) (.var .vz),rfl⟩ d h
  rw [test,v] at h
  have q := Trace.fundamental (J := Empty) t (fun _ e d => inputs e d) (by
    intro _ i
    cases i with
    | vz => exact Trace.endpoint 0
    | vs i => cases i with
      | vz => exact Trace.letter 0
      | vs i => cases i)
  rcases Trace.church q with l | ⟨w,_,r⟩
  · exact (b none ⟨.con 0,rfl⟩ (fun z => nomatch z)
      ((l Empty.elim (fun _ => up) (fun _ => some 0) none (some n)).trans h)).elim
  · obtain ⟨k,f,g⟩ := letters w
    have h' := (congrFun ((r Empty.elim (fun _ => up) (fun _ => some 0) id).trans f)
      (some n)).symm.trans h
    have z : k = 0 := Nat.add_right_cancel (show k+n = 0+n by
      rw [Nat.zero_add]
      exact Option.some.inj h')
    apply Powers.recognize.mp
    rw [observe,eval_sub]
    have env : (fun {a} (i : Var [o,U] a) => eval dark nil (shut i)) =
        @inputs (fun _ => black U) (fun _ => none) := by
      funext a i
      cases i with
      | vz => rfl
      | vs i => cases i with
        | vz => rfl
        | vs i => cases i
    rw [env]
    exact (congrFun (((r Empty.elim (fun _ => black U) (fun _ => none) up).trans
      (g z _ (fun _ => up) up)).trans (r Empty.elim (fun _ => up) (fun _ => some 0) up).symm)
      (some 0)).trans v

def send (p : Tm [T] C) : Model (Ask 0 T) :=
  fun y => test (run p y)

/-- If the source has no solution, the callback cannot produce n
on any safe term. This is the induction step for nested calls. -/
theorem send_safe (p : Tm [T] C) (h : ¬ Solvable ⟨[T],C,p,numeral n⟩) :
    Safe n (Ask 0 T) (send p) := by
  rintro _ ⟨u,rfl⟩ s e
  have a : Safe n C (eval dark base (plug u p)) := by
    rw [Marker.eval_plug dark base u p nil]
    apply safe
    · intro _ i
      cases i with
      | vz => exact ⟨u,rfl⟩
      | vs i => cases i
    · intro _ i
      cases i with
      | vz => exact s
      | vs i => cases i
  have r := close _ a (by rw [Marker.eval_plug dark base u p nil]; exact e)
  rw [plug,sub_sub] at r
  exact h ⟨_,r⟩


/-- The same closed term as cleanTm in the queue construction. -/
def check : Tm Γ (C ⇒ C) :=
  .lam (.lam (.lam (.app (.app (.var (.vs (.vs .vz))) (.lam (.var .vz)))
    (.app (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))) (.var .vz)))))

def argument (p : Tm [T] C) : Tm [o,U] (Ask 0 T) :=
  .lam (.app (.app (.app check (ren (rlift keep) p)) (.var (.vs (.vs .vz))))
    (.var (.vs .vz)))

def instanceAt (n : Nat) (p : Tm [T] C) : Problem :=
  ⟨[Subject 0 T],C,outer (argument p),numeral n⟩

theorem eval_arg (p : Tm [T] C) : eval dark base (argument p) = send p := by
  funext y
  let e := @extend [o,U] T Counts y base
  have h : (fun {b} (j : Var [T] b) => e (rlift keep j)) = @extend [] T Counts y nil := by
    funext _ j
    cases j with
    | vz => rfl
    | vs j => cases j
  change test (eval dark e (ren (rlift keep) p)) = _
  rw [eval_ren,h]
  rfl

theorem solves_iff (p : Tm [T] C) (σ : Sub [Subject 0 T] []) :
    Solves (instanceAt n p) σ ↔ eval dark nil (σ .vz) (send p) = some n := by
  rw [← eval_arg]
  exact Numeral.eval_outer _ _

theorem choose (p : Tm [T] C) {t : Tm [] T} (h : Conv (plug t p) (numeral n)) :
    Solves (instanceAt n p) (push (Marker.choose 0 t) empty) := by
  apply (solves_iff _ _).mpr
  change send p (eval dark (extend (send p) nil) (sub empty t)) = some n
  have e := h.semantic dark nil
  rw [Marker.eval_plug dark nil t p nil] at e
  have k (i : Nat) (x : Option Nat) : Powers.power id i x = x := by
    induction i with
    | zero => rfl
    | succ _ ih => exact ih
  erw [Marker.closed dark _ t nil,send,run,e,test,Powers.eval_numeral]
  exact (k _ _).trans (Powers.numeral_read n)

/-- Arbitrary typed tests, arbitrary nesting, every n including 0 and 1. -/
theorem one_number (p : Tm [T] C) (n : Nat) :
    Solvable (instanceAt n p) ↔ Solvable ⟨[T],C,p,numeral n⟩ := by
  constructor
  · rintro ⟨σ,h⟩
    apply Classical.byContradiction
    intro k
    have s := safe (n := n) (σ .vz) nil (fun i => nomatch i) (fun i => nomatch i)
    exact s _ ⟨argument p,eval_arg p⟩ (send_safe p k) ((solves_iff _ _).mp h)
  · rintro ⟨σ,h⟩
    have e : @push [] [] T (σ .vz) empty = @σ := by
      funext _ j
      cases j with
      | vz => rfl
      | vs i => cases i
    have k : Conv (plug (σ .vz) p) (numeral n) := by rw [plug,e]; exact h
    exact ⟨_,choose p k⟩


/-- To change the target by r, first add r steps to the source.
These steps lie inside the test, never in front of a nested call. -/
def pad (r : Nat) : Tm Γ (C ⇒ C) :=
  .lam (.lam (.lam (Powers.word (.var (.vs .vz))
    (.app (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))) (.var .vz)) r)))

theorem pad_iff (p : Tm [T] C) (σ : Sub [T] []) (r n : Nat) :
    Conv (sub σ (.app (pad r) p)) (numeral (r+n)) ↔ Conv (sub σ p) (numeral n) := by
  rw [← Powers.recognize,← Powers.recognize,observe,observe,eval_sub,eval_sub]
  let e : Assignment Counts [T] := fun i => eval dark nil (σ i)
  let d := @extend [U,C,T] o Counts (some 0)
    (extend (a := U) (D := Counts) up (extend (eval dark e p) e))
  have h (v : Option Nat) : Powers.power up r v = some (r+n) ↔ v = some n := by
    induction r with
    | zero => rw [Nat.zero_add]; rfl
    | succ r ih =>
      rw [Powers.power,Nat.succ_add,← ih]
      cases Powers.power up r v <;> simp [up]
  apply Iff.trans _ (h (eval dark e p up (some 0)))
  exact iff_of_eq (congrArg (fun w => w = some (r+n))
    (Powers.eval_word dark d (.var (.vs .vz))
      (.app (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))) (.var .vz)) r))

theorem shifted (p : Tm [T] C) (r n : Nat) :
    Solvable (instanceAt (r+n) (.app (pad r) p)) ↔ Solvable ⟨[T],C,p,numeral n⟩ := by
  rw [one_number]
  exact exists_congr (fun σ => pad_iff p σ r n)

end Matching.Adversary.Avoid
