import Leaf

/-! The dependent call also escapes the checks with a variable as the
    observed result. That variable cannot be supplied as a closed answer. -/
namespace Matching.Demand.BoundTarget
open Examples Counting

abbrev T := H ⇒ D
def target := ident A []
def problem := single (.app (.var .vz : Tm [T] T) Reentry.back) target

/-- Invalidation uses a one-head observation of the hidden argument.
    The requested output may itself be a larger code. -/
structure Trial where
  target : Tm [] D
  slot : Fin (frame target).limit
  shines : (frame target).read ((frame target).clip (fun _ => some (.var 0))) slot.val =
    some (.var 0)
  out : (frame target).Value A
  hit : ((frame target).view D).down (fun _ => out) 0 = some (nf target)

namespace Trial
variable (w : Trial)
abbrev F := frame w.target
def problem := single (.app (.var .vz : Tm [T] T) Reentry.back) w.target
def yes : w.F.Value A := w.F.clip (fun _ => some (.var 0))
def fail : w.F.Value A := fun _ => none
def root : w.F.Value H := w.F.denote (Reentry.back (Γ := []))
def first : w.F.Value R := fun q => q w.yes
def just (q : w.F.Value D) : w.F.Value R := fun u =>
  if (w.F.table D).eq u q then q w.yes else w.fail

theorem same (q : w.F.Value D) : w.just q q = q w.yes :=
  ite_eq_left (((w.F.table D).correct q q).mpr rfl)

theorem other {q u : w.F.Value D} (ne : u ≠ q) : w.just q u = w.fail :=
  ite_eq_right (fun h => ne (((w.F.table D).correct _ _).mp h))

theorem misses (q : w.F.Value D) (nz : q w.yes ≠ w.fail) : w.root (w.just q) = w.fail := by
  change w.just q (fun x => w.just q (fun _ => x)) = w.fail
  apply w.other
  intro e
  have y : w.just q (fun _ => w.yes) = q w.yes := congrFun e w.yes
  by_cases h : (fun _ => w.yes) = q
  · have n : w.just q (fun _ => w.fail) = q w.fail := congrFun e w.fail
    have ne : (fun _ => w.fail) ≠ q := by
      intro eq
      apply nz
      rw [← eq]
    rw [w.other ne,← h] at n
    exact nz ((congrFun h w.yes).symm.trans n.symm)
  · rw [w.other h] at y
    exact nz y.symm

theorem invalid : ¬ Valid w.F H w.root := by
  intro h
  obtain ⟨l,_,hit,d,p⟩ :=
    ((arrow (a := R) (b := A)).mp h w.first).2 w.slot (.var 0) w.shines
  have len : l.length ≤ 1 := Nat.le_trans (length_le hit) d
  cases l with
  | nil =>
    have bad := p (fun _ => w.fail) (by intro _ i; cases i)
    change w.F.read w.fail w.slot.val = some (.var 0) at bad
    unfold Frame.read at bad
    split at bad <;> cases bad
  | cons s ss =>
    have e : ss = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      (Nat.le_of_succ_le_succ len))
    subst ss
    obtain ⟨q,i⟩ := s
    obtain ⟨c,seen⟩ := hit _ List.mem_cons_self
    change w.F.read (q w.yes) i.val = some c at seen
    have nz : q w.yes ≠ w.fail := by
      intro f
      rw [f] at seen
      unfold Frame.read at seen
      split at seen <;> cases seen
    have bad := p (w.just q) (by
      intro u m
      rw [List.mem_singleton.mp m]
      change w.F.read (w.just q q) i.val = w.F.read (q w.yes) i.val
      rw [w.same])
    rw [w.misses q nz] at bad
    change w.F.read w.fail w.slot.val = some (.var 0) at bad
    unfold Frame.read at bad
    split at bad <;> cases bad

def select : w.F.Value T := fun x =>
  if (w.F.table H).eq x w.root then (fun _ => w.out) else (fun _ => w.fail)

def set (x : w.F.Value T) : Env w.problem := extend (Γ := []) (a := T)
  (D := w.F.Base) x (fun i => nomatch i)

theorem accepts_root : w.select w.root = (fun _ => w.out) :=
  ite_eq_left (((w.F.table H).correct _ _).mpr rfl)

theorem only {x : w.F.Value H} (h : x ≠ w.root) : w.select x = (fun _ => w.fail) :=
  ite_eq_right (fun e => h (((w.F.table H).correct _ _).mp e))

theorem full_read (v : w.F.Value T) : read w.problem (w.set v) =
    (w.F.view D).down (v w.root) 0 := rfl

theorem at_path (v : w.F.Value T) (x : w.F.Value H) (a : w.F.Value A) (i : Path w.F A) :
    see (model w.problem) T (w.set v .vz) (x,a,i) = w.F.read (v x a) i.val := rfl

theorem excludes (lhs : Tm [T] D)
    (good : Success (single lhs w.target) (w.set w.select))
    (miss : read (single lhs w.target) (w.set (fun _ _ => w.fail)) = none)
    (k : Nat) : guard (single lhs w.target) k = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,m,p⟩ := guard_iff.mp h (w.set w.select) good
  have noneLeft : s .vz = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j r
    obtain ⟨t,u,_⟩ := m .vz
    obtain ⟨c,v⟩ := u j r
    change Path w.F T at j
    obtain ⟨x,a,i⟩ := j
    have valid : Valid w.F H x := ((pair (a := H) (b := D) (F := w.F) x (a,i)).mp (t _ r)).1
    have ne : x ≠ w.root := fun e => w.invalid (e ▸ valid)
    erw [w.at_path w.select x a i,w.only ne] at v
    unfold Frame.read at v
    split at v <;> cases v
  have bad := p (w.set (fun _ _ => w.fail)) (by
    intro a i
    cases i with
    | vz =>
      intro x t
      exact False.elim (List.not_mem_nil (noneLeft ▸ (show x ∈ s .vz from t)))
    | vs i => cases i)
  unfold Success at bad
  erw [miss] at bad
  cases bad

theorem rejects (k : Nat) : guard w.problem k = false := by
  have good : Success w.problem (w.set w.select) := by
    rw [Success,w.full_read,w.accepts_root]
    exact w.hit
  exact w.excludes _ good rfl k

end Trial

def identityTrial : Trial :=
  ⟨target,⟨1,by decide⟩,rfl,(frame target).clip (fun _ => some (.var 0)),rfl⟩

theorem rejects (k : Nat) : guard problem k = false := identityTrial.rejects k

theorem no_answer (P : Problem) (unchanged : Focus.prepare P = P)
    (rest : Focus.residual P = P) (direct : Focus.direct? P = none)
    (fail : AtomPath.sorted P = false) (rej : ∀ k, guard P k = false) :
    Focus.answer? P = none := by
  have z : sufficientTests P = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨k,p⟩ := (maximal _).mp h
    rw [rej] at p
    cases p
  have d : Demand.check? P = none := by
    rw [Demand.check?,accepts,fail,z]; rfl
  have no : Focus.check? P = none := by
    rw [Focus.check?,d]
    exact (congrArg Demand.check? unchanged).trans d
  rw [Focus.answer?,rest,Focus.tryRest,direct,no]

theorem unanswered : Solvable problem ∧ Focus.can 0 target = false ∧
    Focus.residual problem = problem ∧ Focus.prepare problem = problem ∧
    Focus.answer? problem = none :=
  ⟨⟨push (.lam (ident A _)) empty,conv_iff.mpr rfl⟩,rfl,rfl,rfl,
    no_answer problem rfl rfl rfl rfl rejects⟩

end Matching.Demand.BoundTarget
