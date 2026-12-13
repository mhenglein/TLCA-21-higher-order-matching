import FrontierRecall

/-! Hide both tests behind another use of the same unknown.
    The first use supplies no constructor before it returns to the
    component. The two distinct target heads force this return. -/
namespace Matching.Frontier.Delayed
open Examples Counting Recall

def outer (z : Obj A) : Obj H := fun k => k (fun _ => z)
def answer (p : Obj Y) (z : Obj A) : Code := p (outer z) 0

def repeatWith (i : Nat) : Tm [Y] A :=
  .app (.var .vz) (.lam (.app (.var .vz)
    (.lam (.app (.var (.vs (.vs .vz))) (tester i)))))

def lhs : Tm [Y] A := .app (.app (.con 5 : Tm [Y] Binary) (repeatWith 1)) (repeatWith 2)
def problem (n : Nat) : Problem := ⟨[Y],A,lhs,target n⟩

def both (p : Obj Y) :=
  binary 5 (answer p (p (sample 1))) (answer p (p (sample 2)))

theorem observed (σ : Sub [Y] []) :
    nf (sub σ lhs) = both (eval rigid reflectVars (σ .vz)) := by
  rw [nf,eval_sub]
  rfl

def Sent (j : Nat) (z : Obj A) (e : Assignment Tree (stack j)) :=
  e (mainVar j) = outer z ∧ ∀ y : Var (stack j) D, e y = fun _ => z

theorem more {j : Nat} {z : Obj A} {e : Assignment Tree (stack j)} (s : Sent j z e) :
    Sent (j+1) z (extend (D := Tree) (a := D) (fun _ => z) e) := by
  refine ⟨s.1,?_⟩
  intro y
  cases y with
  | vz => rfl
  | vs x => exact s.2 x

theorem initial (z : Obj A) : Sent 0 z (extend (outer z) reflectVars) :=
  ⟨rfl,by intro y; cases y with | vs x => cases x⟩

theorem dispatch (j n : Nat) (t : Tm (stack j) A) (l : Long t) (d : depth t ≤ n)
    (x y : Obj A) (e f : Assignment Tree (stack j)) (h : Sent j x e) (p : Sent j y f) :
    root (Counting.read e t) = root (Counting.read f t) ∨ Counting.read e t = x 0 ∧ Counting.read f t = y 0 := by
  induction n generalizing j with
  | zero => cases t <;> simp [depth] at d
  | succ n ih =>
    rcases split_long l with ⟨a,i,v⟩ | ⟨w,u,rfl⟩ | ⟨v,w,_,rfl⟩
    · exact Or.inl ((const_root v e).trans (const_root v f).symm)
    · cases u with
      | lam inside =>
        unfold Counting.read
        simp only [eval,h.1,p.1]
        exact ih (j+1) _ inside (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ
          (Nat.le_trans (Nat.le_max_right _ _) d))) _ _ (more h) (more p)
    · right
      simp only [Counting.read,eval,h.2 v,p.2 v]
      trivial

theorem returns {t : Tm [] Y} (l : Long t) (x y : Obj A)
    (ne : root (answer (eval rigid reflectVars t) x) ≠ root (answer (eval rigid reflectVars t) y)) :
    answer (eval rigid reflectVars t) x = x 0 ∧ answer (eval rigid reflectVars t) y = y 0 := by
  cases l with
  | lam h =>
    exact (dispatch 0 _ _ h (Nat.le_refl _) _ _ _ _ (initial x) (initial y)).resolve_left ne

theorem top (i n : Nat) : root (goal i n) = .con i := by
  cases n <;> rfl

theorem expose (n : Nat) (σ : Sub [Y] []) (h : Solves (problem n) σ)
    (l : Long (σ .vz)) : Solves (instanceAt n) σ := by
  have q : nf (sub σ lhs) = nf (target n) := h.same_nf
  rw [observed,target_code] at q
  have e := (Code.app.inj (Code.app.inj q).2.1).2.2
  have f := (Code.app.inj q).2.2
  let v := eval rigid reflectVars (σ .vz)
  have w := returns l (v (sample 1)) (v (sample 2)) (by rw [e,f,top,top]; decide)
  apply conv_iff.mpr
  change nf (sub σ Counting.left) = nf (target n)
  rw [left_nf,target_code]
  exact pair_eq (binary 5) (w.1.symm.trans e) (w.2.symm.trans f)

theorem replay_answer (j : Nat) (z : Obj A) (e : Assignment Tree (stack j))
    (h : Sent j z e) (p : 0 < j) : Counting.read e (replay j) = z 0 := by
  cases j with
  | zero => omega
  | succ j => simp only [replay,Counting.read,eval,h.2 .vz]

theorem collect_answer (n j : Nat) (z : Obj A) (e : Assignment Tree (stack j))
    (h : Sent j z e) (p : 0 < n+j) : Counting.read e (collect n j) = z 0 := by
  induction n generalizing j with
  | zero => exact replay_answer j z e h (by omega)
  | succ n ih =>
    simp only [collect,Counting.read,eval,h.1]
    exact ih (j+1) _ (more h) (by omega)

theorem success (n : Nat) (p : 0 < n) :
    Solves (problem n) (push (solution n) empty) := by
  let σ : Sub [Y] [] := push (solution n) empty
  apply conv_iff.mpr
  change nf (sub σ lhs) = nf (target n)
  have bothTests : nf (sub σ Counting.left) = nf (target n) := (Recall.success n).same_nf
  have yes (z : Obj A) : answer (eval rigid reflectVars (σ .vz)) z = z 0 :=
    collect_answer n 0 z _ (initial z) p
  rw [observed,← bothTests,left_nf,both,yes,yes]

end Matching.Frontier.Delayed
