import Alternating

namespace Matching.AtomPath

open Interpolation Examples

/-- On a closed first-order tree, one step goes from a fully applied
    constructor to one of its arguments. A leaf has depth zero. -/
def branchDepth : Code → Nat
  | .var _ | .con _ => 0
  | .lam t => branchDepth t
  | .app _ f t => max (branchDepth f) (1 + branchDepth t)

def FirstOrder : Code → Prop
  | .con _ => True
  | .app (.atom _) f t => FirstOrder f ∧ FirstOrder t
  | _ => False

theorem le_branch (i : Nat) (t : Code) : changes i t ≤ branchDepth t := by
  induction t generalizing i with
  | var | con => exact Nat.le_refl _
  | lam t ih => exact ih _
  | app a f t hf ht =>
    have le : gap i a.result ≤ 1 := by unfold gap; split <;> decide
    exact Nat.max_le.mpr ⟨Nat.le_trans (hf i) (Nat.le_max_left _ _),
      Nat.le_trans (Nat.add_le_add le (ht _)) (Nat.le_max_right _ _)⟩

def Tight (P : Problem) (d : Nat) :=
  FirstOrder (nf P.rhs) ∧ branchDepth (nf P.rhs) = d ∧
  changes P.result.result (nf P.rhs) = d ∧
  (∃ t, Fits P t ∧ changes P.result.result (code t) = d+1) ∧
  ∀ t, Fits P t → d+1 ≤ changes P.result.result (code t)

namespace Alternating

abbrev PairTy (n : Nat) := T n ⇒ T n ⇒ T (n+1)

def raise {Γ : Ctx} (t : Tm Γ A) : (n : Nat) → Tm Γ (T n)
  | 0 => t
  | n+1 => .app (.con 7) (raise t n)

def lhs (n : Nat) : Tm [X n] (T (n+1)) :=
  .app (.app (.con 5 : Tm _ (PairTy n)) (.app (.var .vz) (.lam (.con 1))))
    (.app (.var .vz) (.lam (.con 2)))

def rhs (n : Nat) : Tm [] (T (n+1)) :=
  .app (.app (.con 5 : Tm _ (PairTy n)) (raise (.con 1) n)) (raise (.con 2) n)

def problem (n : Nat) : Problem := ⟨[X n],T (n+1),lhs n,rhs n⟩

def witness (n : Nat) : Tm [] (X n) := .lam (raise (.app (.var .vz) (.con 0)) n)

def pair (n : Nat) (s t : Code) := Code.app (T n) (.app (T n) (.con 5) s) t

theorem runs {Γ : Ctx} (e : Assignment Tree Γ) (t : Tm Γ A) (i : Nat)
    (h : eval rigid e t 0 = .con i) (n : Nat) :
    eval rigid e (raise t n) 0 = tower i n := by
  induction n with
  | zero => exact h
  | succ n ih => exact congrArg (Code.app (T n) (.con 7)) ih

theorem right_code (n : Nat) :
    nf (rhs n) = pair n (tower 1 n) (tower 2 n) := by
  have p := runs (Γ := []) reflectVars (.con 1) 1 rfl n
  have q := runs (Γ := []) reflectVars (.con 2) 2 rfl n
  exact congr (congrArg (pair n) p) q

theorem left_code (n : Nat) (σ : Sub [X n] []) :
    nf (sub σ (lhs n)) = pair n (eval rigid reflectVars (σ .vz) (sample 1) 0)
      (eval rigid reflectVars (σ .vz) (sample 2) 0) := rfl

theorem yes (n : Nat) : Solvable (problem n) := by
  refine ⟨push (witness n) empty,conv_iff.mpr ?_⟩
  change nf (sub (push (witness n) empty) (lhs n)) = nf (rhs n)
  rw [left_code,right_code]
  have p (i : Nat) := runs (env i) (.app (.var .vz) (.con 0)) i rfl n
  exact congr (congrArg (pair n) (p 1)) (p 2)

theorem tower_cost (i n : Nat) :
    FirstOrder (tower i n) ∧ branchDepth (tower i n) = n ∧
    changes (shade n) (tower i n) = n := by
  induction n with
  | zero => exact ⟨trivial,rfl,rfl⟩
  | succ n ih =>
    refine ⟨⟨trivial,ih.1⟩,?_⟩
    simp only [tower,branchDepth,changes,T,Ty.result,flip,ih.2.1,ih.2.2]
    omega

theorem depth_cost (n : Nat) :
    FirstOrder (nf (rhs n)) ∧ branchDepth (nf (rhs n)) = n+1 ∧
    changes (shade (n+1)) (nf (rhs n)) = n+1 := by
  rw [right_code]
  obtain ⟨u,d,c⟩ := tower_cost 1 n
  obtain ⟨v,e,k⟩ := tower_cost 2 n
  refine ⟨⟨⟨trivial,u⟩,v⟩,?_⟩
  simp only [pair,branchDepth,changes,T,Ty.result,flip,d,c,e,k]
  omega

theorem force_changes (n : Nat) (σ : Sub [X n] []) (l : Long (σ .vz))
    (s : Solves (problem n) σ) :
    n + 1 ≤ changes (shade n) (code (σ .vz)) := by
  have h : nf (sub σ (lhs n)) = nf (rhs n) := Conv.same_nf s
  rw [left_code,right_code] at h
  generalize eq : σ .vz = u at l h ⊢
  cases l with
  | lam l =>
    rename_i v
    exact below n v l (Code.app.inj (Code.app.inj h).2.1).2.2 (Code.app.inj h).2.2

theorem lower_bound (n : Nat) (t : Answer (problem n)) (f : Fits (problem n) t) :
    n + 2 ≤ changes (shade (n+1)) (code t) := by
  obtain ⟨⟨σ,rfl,l⟩,e⟩ := f
  have z := force_changes n σ (l .vz) ((unpack (lhs n) σ).symm.trans e)
  let ρ : Ren [] [X n ⇒ T (n+1)] := shift
  have p := (same_profile (σ (a := X n) .vz) ρ (shade n)).2
  change n + 2 ≤ max 0 (gap (shade (n+1)) (shade n) +
    changes (shade n) (code (ren ρ (σ (a := X n) .vz))))
  rw [p,flip]
  omega

theorem tight (n : Nat) : Tight (problem n) (n+1) := by
  obtain ⟨u,d,c⟩ := depth_cost n
  refine ⟨u,d,c,?_,lower_bound n⟩
  obtain ⟨t,p⟩ := (canonical_iff _).mp (yes n)
  obtain ⟨w,h,_,b,_⟩ := improve (P := problem n) p
  have a : fuel (problem n) = n+2 := congrArg Nat.succ c
  rw [a] at b
  exact ⟨w,h,Nat.le_antisymm b (lower_bound n w h)⟩

end Alternating

theorem sharp (d : Nat) : ∃ P, Tight P d := by
  cases d with
  | zero => exact ⟨leaf,trivial,rfl,rfl,leaf_exact.2⟩
  | succ n => exact ⟨_,Alternating.tight n⟩

open Visibility

def Least (P : Problem) (t : Answer P) :=
  Fits P t ∧ ∀ u, Fits P u → heads (code t) ≤ heads (code u)

theorem least_exists {P : Problem} (p : Solvable P) : ∃ t, Least P t := by
  obtain ⟨t,h⟩ := (canonical_iff P).mp p
  suffices ∀ k, ∀ t, Fits P t → heads (code t) ≤ k → ∃ u, Least P u from
    this _ t h (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro t _ l
    have x := head_count (code t) 0
    omega
  | succ k ih =>
    intro t s l
    by_cases p : ∃ u, Fits P u ∧ heads (code u) ≤ k
    · obtain ⟨u,q,z⟩ := p
      exact ih u q z
    · refine ⟨t,s,?_⟩
      intro u q
      have x : ¬ heads (code u) ≤ k := fun z => p ⟨u,q,z⟩
      omega

theorem one_more {P : Problem} {t : Answer P} (h : Least P t) :
    changes P.result.result (code t) ≤ branchDepth (nf P.rhs) + 1 :=
  Nat.le_trans (smallest h.1 h.2) (Nat.succ_le_succ (le_branch _ _))

theorem tight_minima (d : Nat) :
    ∃ P, FirstOrder (nf P.rhs) ∧ branchDepth (nf P.rhs) = d ∧
      (∃ t, Least P t) ∧ ∀ u, Least P u → changes P.result.result (code u) = d+1 := by
  obtain ⟨P,tree,dep,_,⟨t,h,_⟩,bound⟩ := sharp d
  have s := (canonical_iff P).mpr ⟨t,h⟩
  refine ⟨P,tree,dep,least_exists s,?_⟩
  intro u m
  have z := one_more m
  rw [dep] at z
  exact Nat.le_antisymm z (bound u m.1)

end Matching.AtomPath
