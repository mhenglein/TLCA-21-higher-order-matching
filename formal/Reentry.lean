import Dispatch

/-! A repeated call with one computed argument. The guard fails for
    every root budget, even though the matching instance has a solution. -/
namespace Matching.Demand.Reentry
open Examples Counting

def again : Tm Γ H :=
  .lam (.app (.var .vz) (.lam (.app (.var (.vs .vz)) (.lam (.var .vz)))))

def target : Tm [] A := .con 0
abbrev F := frame target
def problem := single (.app (.var .vz : Tm [Y] Y) again) target

def yes : F.Value A := F.denote target
def nilVal : F.Value A := fun _ => none
def slot : Path F A := (⟨0,by decide⟩ : Fin F.limit)
def root : F.Value H := F.denote (again (Γ := []))
def first : F.Value R := fun q => q yes

def just (q : F.Value D) : F.Value R := fun u =>
  if (F.table D).eq u q then yes else nilVal

theorem same (q : F.Value D) : just q q = yes :=
  ite_eq_left (((F.table D).correct q q).mpr rfl)

theorem other {q u : F.Value D} (ne : u ≠ q) : just q u = nilVal :=
  ite_eq_right (fun h => ne (((F.table D).correct _ _).mp h))

theorem fails (q : F.Value D) (z : q ≠ fun _ => nilVal) :
    see F A (root (just q)) slot = none := by
  change see F A (just q (fun _ => just q (fun x => x))) slot = none
  by_cases h : (fun x : F.Value A => x) = q
  · erw [← h,same,other]
    · rfl
    · intro e
      have k := congrFun e nilVal
      have n : some (Code.con 0) = none := congrArg (fun x => see F A x slot) k
      cases n
  · rw [other h,other (Ne.symm z)]
    rfl

theorem invalid_if (v : F.Value H)
    (yesFirst : see F A (v first) slot = some (.con 0))
    (emptyMiss : see F A (v (fun _ => nilVal)) slot = none)
    (fails : ∀ q : F.Value D, q ≠ (fun _ => nilVal) → q yes = yes → see F A (v (just q)) slot = none) :
    ¬ Valid F H v := by
  intro h
  obtain ⟨l,_,hit,d,p⟩ :=
    ((arrow (a := R) (b := A)).mp h first).2 slot (.con 0) yesFirst
  have len : l.length ≤ 1 := Nat.le_trans (length_le hit) d
  cases l with
  | nil =>
    have bad := p (fun _ => nilVal) (by intro _ i; cases i)
    rw [emptyMiss] at bad
    cases bad
  | cons s ss =>
    have e : ss = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
      (Nat.le_of_succ_le_succ len))
    subst ss
    obtain ⟨q,i⟩ := s
    have eq : (i : Fin 1) = slot := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    subst i
    obtain ⟨c,w⟩ := hit _ List.mem_cons_self
    change F.read (q yes) 0 = some c at w
    have nz : q ≠ fun _ => nilVal := by
      intro f
      rw [f] at w
      cases w
    have hq : q yes = yes := by
      funext z
      have zz : z = (slot : Fin F.limit) :=
        Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z.isLt))
      rw [zz]
      change ((q yes) slot).map Subtype.val = some c at w
      obtain ⟨x,g,_⟩ := Option.map_eq_some_iff.mp w
      have claim : x.val = .con 0 := List.mem_singleton.mp x.property
      rw [g]
      exact congrArg some (Subtype.ext claim)
    have bad := p (just q) (by
      intro u m
      rw [List.mem_singleton.mp m]
      change F.read (just q q) 0 = F.read (q yes) 0
      rw [same,hq])
    rw [fails q nz hq] at bad
    cases bad

theorem invalid : ¬ Valid F H root := invalid_if root rfl rfl (fun q e _ => fails q e)

def accepts (v : F.Value H) : F.Value Y :=
  fun x => if (F.table H).eq x v then yes else nilVal

def set (x : F.Value Y) : Env problem := extend (Γ := []) (a := Y)
  (D := F.Base) x (fun i => nomatch i)

def ask (v : Tm [Y] H) := single (.app (.var .vz) v) target

theorem rejected_if (v : Tm [Y] H) (r : F.Value H)
    (fixed : eval F.interp (set (accepts r)) v = r) (badRoot : ¬ Valid F H r) (k : Nat) :
    guard (ask v) k = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have good : Success (ask v) (set (accepts r)) := by
    change see F A (accepts r (eval F.interp (set (accepts r)) v)) slot = some (Code.con 0)
    rw [fixed,accepts,ite_eq_left (((F.table H).correct _ _).mpr rfl)]
    rfl
  obtain ⟨s,m,p⟩ := guard_iff.mp h (set (accepts r)) good
  have noneLeft : s .vz = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j mbr
    obtain ⟨t,u,_⟩ := m .vz
    obtain ⟨c,v⟩ := u j mbr
    change Path F Y at j
    obtain ⟨x,i⟩ := j
    have valid : Valid F H x := ((pair (a := H) (b := A) (F := F) x i).mp (t _ mbr)).1
    change see F A (accepts r x) i = some c at v
    rw [accepts] at v
    split at v
    · next e => exact badRoot ((((F.table H).correct _ _).mp e) ▸ valid)
    · have z : see F A nilVal i = none := by
        change F.read nilVal i.val = none
        unfold Frame.read
        split <;> rfl
      rw [z] at v
      cases v
  have bad := p (set (fun _ => nilVal)) (by
    intro a i
    cases i with
    | vz =>
      intro x t
      exact False.elim (List.not_mem_nil (noneLeft ▸ (show x ∈ s .vz from t)))
    | vs i => cases i)
  change (none : Option Code) = some (.con 0) at bad
  cases bad

theorem rejected (k : Nat) : guard problem k = false :=
  rejected_if again root rfl invalid k

theorem outside : Solvable problem ∧ AtomPath.sorted problem = false ∧
    ∀ k, decide? problem k = none := by
  refine ⟨⟨push (.lam (.con 0)) empty,conv_iff.mpr rfl⟩,by decide,fun k => ?_⟩
  rw [decide?,rejected]
  rfl

end Matching.Demand.Reentry
