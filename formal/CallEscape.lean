import CallUniform

/-! From an input missed by all the finite tests to arbitrarily large
minimal lists of successful calls. Only columns that survive *every*
budget, at proper even argument depth, can be obstructions. -/
namespace Matching.CallSource

open Rows CallDemand

variable {P : Problem} {F : Frame} {a A : Ty} {d M k : Nat} {h : 2 ≤ d}
  {v : Tuple P} {D : Needs (frame P.rhs) P.unknowns}

theorem reject_sample (fix : Fixed P v) (plan : Plan P h v D)
    (x : Var P.unknowns A) (miss : ¬ Named (frame P.rhs) P.alphabet A (v x))
    (len : (queries (frame P.rhs) A).length ≤ M) (le : M ≤ k) :
    ¬ Sample P (frame P.rhs) h A M k := by
  intro s
  obtain ⟨n,b,pos,q,c,l,_⟩ := forced fix plan x miss
  have b' := Nat.le_trans b len
  have hk := Nat.le_trans b' le
  have hk' := Nat.le_trans pos hk
  have fit : Fit P (frame P.rhs) h A (initial _ n) :=
    ⟨List.nil_subset _,(by intro i t y; cases y),(by intro t y; cases y)⟩
  have a : A ∈ P.palette :=
    List.mem_flatMap.mpr ⟨A,List.mem_append_left _ x.mem,A.mem_pieces⟩
  have t := (LimitTest.universal_iff v).mp fix.1.2 k hk' x
  have w : Answer (frame P.rhs) P.alphabet h A (initial _ n) A (fun _ => v x) :=
    (recover le s t b' (fun _ => (0 : Fin 1)) fit (hk := hk)
      (fun {_ _} p => False.elim p) a).2
  exact unmet fix plan x miss l (w.2 (fun j => .first j) q c (fun i => (l.1 i).2))

def Escape (P : Problem) (F : Frame) (h : 2 ≤ d) (A : Ty) (M : Nat) :=
  ∃ n ≤ M, ∃ Γ : Ctx, ∃ e : Env F n Γ, Fit P F h A e ∧
    ∃ t ∈ P.palette, Critical A t ∧ ∃ y, Failure F P.alphabet h (Marked F A n) e t y ∧
      ∃ j ≤ n * (queries F t).length, M < j ∧ Missing F P.alphabet h e t y j ∧
        ∀ l, Missing F P.alphabet h e t y l → j ≤ l

theorem escape (fix : Fixed P v) (plan : Plan P h v D) (x : Var P.unknowns A)
    (miss : ¬ Named (frame P.rhs) P.alphabet A (v x))
    (len : (queries (frame P.rhs) A).length ≤ M) :
    Escape P (frame P.rhs) h A M := by
  obtain ⟨k,l,w⟩ := uniform (frame P.rhs) P.alphabet P.palette M
  apply Classical.byContradiction
  intro no
  apply reject_sample fix plan x miss len l
  intro n hm hk Γ e f t z c y u bad
  have g : Failure (frame P.rhs) P.alphabet h (Marked _ A n) e t y :=
    ⟨f.2.1,f.2.2,w n hm e f.1 hk t z y u,bad⟩
  obtain ⟨j,b,_,m,r⟩ := shortest g
  exact ⟨j,Nat.le_of_not_lt (fun lt => no ⟨n,hm,Γ,e,f,t,z,c,y,g,j,b,lt,m,r⟩),m⟩

/-- One unknown works for all choices of d and all sufficiently
large caps M. Failure here means failure of the exact stopping condition. -/
theorem unbounded (bad : ¬ LimitTest.Suffices P) :
    ∃ A ∈ P.unknowns, ∀ d, ∀ h : 2 ≤ d, ∀ M, (queries (frame P.rhs) A).length ≤ M →
      Escape P (frame P.rhs) h A M := by
  obtain ⟨e,f,⟨A,x,no⟩,_⟩ := obstruction bad
  exact ⟨A,x.mem,fun _ h _ len => escape f (full f.1.2 f.1.1 h) x no len⟩

/-- A single successful query kind cannot overflow its own row cap. -/
theorem branching {n j : Nat} (b : n ≤ M) (len : j ≤ n * (queries F a).length)
    (g : M < j) : 1 < (queries F a).length := by
  apply Nat.lt_of_not_ge
  intro r
  have p := Nat.mul_le_mul_left n r
  rw [Nat.mul_one] at p
  exact Nat.not_le_of_lt g (Nat.le_trans len (Nat.le_trans p b))

theorem arrow_at_one {n j : Nat} (z : F.limit = 1)
    (b : n ≤ M) (len : j ≤ n * (queries F a).length) (g : M < j) :
    ∃ u t, a = u ⇒ t := by
  cases a with
  | atom i =>
    have v := branching b len g
    simp only [queries,z] at v
    exact (Nat.lt_irrefl _ v).elim
  | arr u t => exact ⟨u,t,rfl⟩

end Matching.CallSource
