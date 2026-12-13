import ForcedWidth

namespace Matching.Recall
open Counting Live Ground Examples

/-- The newest y is outside the word of all previous y's.
    End with a fresh call to x that ignores its argument. -/
def replay : (j : Nat) → Tm (stack j) A
  | 0 => .app (.var (mainVar 0)) (.lam (.con 0))
  | j+1 => .app (.var .vz) (ren shift (replay j))

def collect : (n j : Nat) → Tm (stack j) A
  | 0, j => replay j
  | n+1, j => .app (.var (mainVar j)) (.lam (collect n (j+1)))

def solution (n : Nat) : Tm [] Y := .lam (collect n 0)

theorem replay_long (j : Nat) : Uses [] (replay j) ∧ Long (replay j) := by
  induction j with
  | zero => exact ⟨⟨trivial,Or.inr ⟨0,rfl,rfl⟩⟩,.base (.app (.var _) (.lam (.base (.con _))))⟩
  | succ j ih =>
    obtain ⟨g,_,l,_⟩ := ren_shape (replay j) (shift (a := D)) ih.1
    exact ⟨⟨trivial,g⟩,.base (.app (.var _) (l ih.2))⟩

theorem collect_long (n j : Nat) : Long (collect n j) := by
  induction n generalizing j with
  | zero => exact (replay_long j).2
  | succ n ih => exact .base (.app (.var _) (.lam (ih (j+1))))

theorem add_letter (j i : Nat) (e : Assignment Tree (stack j)) :
    read (extend (rigid D i) e) (replay (j+1)) = unary i (read e (replay j)) := by
  have w := eval_ren rigid (replay j) (shift (a := D)) (extend (rigid D i) e)
  exact congrArg (unary i) (congrFun w 0)

theorem build (n j i : Nat) (e : Assignment Tree (stack j))
    (m : e (mainVar j) = sample i) :
    read e (collect n j) = output i n (read e (replay j)) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [collect,main_read i _ _ m,output]
    have part (q : Nat) :
        read (extend (rigid D q) e) (collect n (j+1)) =
        output i n (unary q (read e (replay j))) := by
      exact (ih (j+1) (extend (rigid D q) e) m).trans (congrArg (output i n) (add_letter j q e))
    exact congr (congrArg (binary i) (part 3)) (part 4)

theorem success (n : Nat) : Solves (instanceAt n) (push (solution n) empty) := by
  apply conv_iff.mpr
  change nf (sub (push (solution n) empty) left) = nf (target n)
  rw [left_nf,target_code]
  have p (i : Nat) := build n 0 i (extend (sample i) reflectVars) rfl
  exact congr (congrArg (binary 5) (p 1)) (p 2)

theorem bound_ctx (j : Nat) : (higher (stack j)).length = j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg Nat.succ ih

theorem fits {j w : Nat} {a : Ty} (t : Tm (stack j) a) (h : j+1 ≤ w) :
    decide (width t ≤ w) = true :=
  decide_eq_true (Nat.le_trans (by_context _) ((bound_ctx j).symm ▸ h))

theorem replay_width (j w : Nat) (h : j+1 ≤ w) : narrow w (replay j) = true := by
  induction j with
  | zero =>
    rw [replay]
    apply (Bool.and_eq_true _ _).mpr
    refine ⟨fits (j := 0) _ h,(Bool.and_eq_true _ _).mpr ⟨?_,?_⟩⟩
    · exact fits (j := 0) _ h
    · exact (Bool.and_eq_true _ _).mpr ⟨fits (j := 0) _ h,rfl⟩
  | succ j ih =>
    rw [replay]
    exact (Bool.and_eq_true _ _).mpr ⟨fits (j := j+1) _ h,(Bool.and_eq_true _ _).mpr
      ⟨fits (j := j+1) (.var (a := D) .vz) h,ren_narrow _ _ (ih (by omega))⟩⟩

theorem collect_width (n j w : Nat) (h : j+n+1 ≤ w) :
    narrow w (collect n j) = true := by
  induction n generalizing j with
  | zero => exact replay_width j w h
  | succ n ih =>
    have b : j+1 ≤ w := by omega
    rw [collect]
    refine (Bool.and_eq_true _ _).mpr ⟨fits (j := j) _ b,(Bool.and_eq_true _ _).mpr
      ⟨?_,(Bool.and_eq_true _ _).mpr ⟨fits (j := j) _ b,ih (j+1) (by omega)⟩⟩⟩
    exact fits (j := j) (.var (mainVar j)) b

theorem exact_live (n w : Nat) : solve (instanceAt n) w = true ↔ n+1 ≤ w := by
  rw [exact_width]
  constructor
  · rintro ⟨σ,s,g⟩
    exact needs n w σ s (g .vz).1 (g .vz).2
  · intro p
    refine ⟨_,success n,?_⟩
    intro a x
    change Var [Y] a at x
    cases x with
    | vs x => cases x
    | vz =>
      have z : width (solution n) ≤ w :=
        Nat.le_trans (by_context _) (Nat.zero_le _)
      exact ⟨.lam (collect_long n 0),(Bool.and_eq_true _ _).mpr
        ⟨decide_eq_true z,collect_width n 0 w (by omega)⟩⟩

/-- The unknown, left side, result sort and the available rigid
    vocabulary can all be held fixed. The target varies. -/
theorem unbounded (w : Nat) : Solvable (instanceAt w) ∧
    ¬ ExistsWidth (instanceAt w) w :=
  ⟨⟨_,success w⟩,fun h => Nat.not_succ_le_self _
    ((exact_live w w).mp ((exact_width _ _).mpr h))⟩

end Matching.Recall
