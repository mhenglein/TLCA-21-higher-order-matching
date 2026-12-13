import Leaf

/-! The dependent call also escapes the checks with a variable as the
    observed result. That variable cannot be supplied as a closed answer. -/
namespace Matching.Demand.BoundTarget
open Examples Counting

abbrev T := H ⇒ D
def target := ident A []
def problem := single (.app (.var .vz : Tm [T] T) Reentry.back) target

abbrev F := frame target
def yes : F.Value A := F.clip (fun _ => some (.var 0))
def fail : F.Value A := fun _ => none
def slot : Path F A := (⟨1,by decide⟩ : Fin F.limit)
def root : F.Value H := F.denote (Reentry.back (Γ := []))
def first : F.Value R := fun q => q yes
def just (q : F.Value D) : F.Value R := fun u =>
  if (F.table D).eq u q then q yes else fail

theorem same (q : F.Value D) : just q q = q yes :=
  if_pos (((F.table D).correct q q).mpr rfl)

theorem other {q u : F.Value D} (ne : u ≠ q) : just q u = fail :=
  if_neg (fun h => ne (((F.table D).correct _ _).mp h))

theorem misses (q : F.Value D) (nz : q yes ≠ fail) : root (just q) = fail := by
  change just q (fun x => just q (fun _ => x)) = fail
  apply other
  intro e
  have y : just q (fun _ => yes) = q yes := congrFun e yes
  by_cases h : (fun _ => yes) = q
  · have n : just q (fun _ => fail) = q fail := congrFun e fail
    have ne : (fun _ => fail) ≠ q := by
      intro eq
      apply nz
      rw [← eq]
    rw [other ne,← h] at n
    exact nz ((congrFun h yes).symm.trans n.symm)
  · rw [other h] at y
    exact nz y.symm

theorem invalid : ¬ Valid F H root := by
  intro h
  obtain ⟨l,_,hit,d,p⟩ :=
    ((arrow (a := R) (b := A)).mp h first).2 slot (.var 0) rfl
  have len : l.length ≤ 1 := Nat.le_trans (length_le hit) d
  cases l with
  | nil =>
    have bad := p (fun _ => fail) (by intro _ i; cases i)
    change (none : Option Code) = some (.var 0) at bad
    cases bad
  | cons s ss =>
    have e : ss = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      (Nat.le_of_succ_le_succ len))
    subst ss
    obtain ⟨q,i⟩ := s
    obtain ⟨c,w⟩ := hit _ List.mem_cons_self
    change F.read (q yes) i.val = some c at w
    have nz : q yes ≠ fail := by
      intro f
      rw [f] at w
      unfold Frame.read at w
      split at w <;> cases w
    have bad := p (just q) (by
      intro u m
      rw [List.mem_singleton.mp m]
      change F.read (just q q) i.val = F.read (q yes) i.val
      rw [same])
    rw [misses q nz] at bad
    cases bad

def select : F.Value T := fun x =>
  if (F.table H).eq x root then (fun _ => yes) else (fun _ => fail)

def set (x : F.Value T) : Env problem := extend (Γ := []) (a := T)
  (D := F.Base) x (fun i => nomatch i)

theorem accepts_root : select root = (fun _ => yes) :=
  if_pos (((F.table H).correct _ _).mpr rfl)

theorem only {x : F.Value H} (h : x ≠ root) : select x = (fun _ => fail) :=
  if_neg (fun e => h (((F.table H).correct _ _).mp e))

theorem full_read (v : F.Value T) : read problem (set v) =
    (F.view D).down (v root) 0 := rfl

theorem at_path (v : F.Value T) (x : F.Value H) (a : F.Value A) (i : Path F A) :
    see (model problem) T (set v .vz) (x,a,i) = F.read (v x a) i.val := rfl

theorem excludes (lhs : Tm [T] D)
    (good : Success (single lhs target) (set select))
    (miss : read (single lhs target) (set (fun _ _ => fail)) = none)
    (k : Nat) : guard (single lhs target) k = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨s,m,p⟩ := guard_iff.mp h (set select) good
  have noneLeft : s .vz = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j r
    obtain ⟨t,u,_⟩ := m .vz
    obtain ⟨c,v⟩ := u j r
    change Path F T at j
    obtain ⟨x,a,i⟩ := j
    have valid : Valid F H x := ((pair (a := H) (b := D) (F := F) x (a,i)).mp (t _ r)).1
    have ne : x ≠ root := fun e => invalid (e ▸ valid)
    erw [at_path select x a i,only ne] at v
    unfold Frame.read at v
    split at v <;> cases v
  have bad := p (set (fun _ _ => fail)) (by
    intro a i
    cases i with
    | vz =>
      intro x t
      exact False.elim (List.not_mem_nil (noneLeft ▸ (show x ∈ s .vz from t)))
    | vs i => cases i)
  unfold Success at bad
  erw [miss] at bad
  cases bad

theorem rejects (k : Nat) : guard problem k = false := by
  have good : Success problem (set select) := by
    rw [Success,full_read,accepts_root]
    rfl
  exact excludes _ good rfl k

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
