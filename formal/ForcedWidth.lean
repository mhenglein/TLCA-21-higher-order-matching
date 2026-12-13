import Depend

namespace Matching.Recall

open Examples Counting Live

def output (i : Nat) : Nat → Code → Code
  | 0, s => s
  | n+1, s => binary i (output i n (unary 3 s)) (output i n (unary 4 s))

def task (b : Bits) (n j : Nat) := output (bin b) n (word b j)

theorem main (b : Bits) (j : Nat) : input b j (mainVar j) = sample (bin b) := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

def off : Bits := fun _ => false
def on : Bits := fun i => decide (i = 0)

theorem aux_key (j : Nat) (y : Var (stack j) D) : input off j y = rigid D 3 := by
  induction j with
  | zero => cases y with | vs y => cases y
  | succ j ih =>
    cases y with
    | vz => rfl
    | vs y => exact ih y

theorem must_call (n j : Nat) (t : Tm (stack j) A) (l : Long t)
    (h : ∀ b, read (input b j) t = task b (n+1) j) :
    ∃ u : Tm (stack (j+1)) A, Long u ∧ t = .app (.var (mainVar j)) (.lam u) := by
  rcases split_long l with ⟨a,i,z⟩ | ⟨v,p,rfl⟩ | ⟨y,v,_,rfl⟩
  · have e := (const_root z (input off j)).trans (const_root z (input on j)).symm
    rw [h,h] at e
    change Code.con 1 = .con 2 at e
    cases e
  · cases p with
    | lam hu => exact ⟨_,hu,rfl⟩
  · have q := (other_read 3 _ _ (aux_key j y) v).symm.trans (h off)
    cases q

theorem advance (n j : Nat) (u : Tm (stack (j+1)) A)
    (h : ∀ b, read (input b j) (.app (.var (mainVar j)) (.lam u)) = task b (n+1) j)
    (b : Bits) : read (input b (j+1)) u = task b n (j+1) := by
  have q := (main_read (bin b) _ _ (main b j) (.lam u)).symm.trans (h b)
  have f : read (extend (rigid D 3) (input b j)) u =
      output (bin b) n (unary 3 (word b j)) := (Code.app.inj (Code.app.inj q).2.1).2.2
  have g : read (extend (rigid D 4) (input b j)) u =
      output (bin b) n (unary 4 (word b j)) := (Code.app.inj q).2.2
  unfold task
  change read (extend (rigid D (tag b (j+1))) (input b j)) u = _
  rw [word,tag]
  split
  · exact g
  · exact f

theorem needed (n j : Nat) (t : Tm (stack j) A) (l : Long t)
    (h : ∀ b, read (input b j) t = task b n j) (w : Nat) (p : narrow w t = true) :
    j + n + 1 ≤ w := by
  induction n generalizing j with
  | zero => exact Nat.le_trans (all_free t h) (root p)
  | succ n ih =>
    obtain ⟨u,m,e⟩ := must_call n j t l h
    rw [e] at p h
    simp only [narrow,Bool.and_eq_true] at p
    have z := ih (j+1) u m (advance n j u h) p.2.2.2
    omega

def targetTerm (i : Nat) : Nat → Tm [] A → Tm [] A
  | 0, s => s
  | n+1, s => .app (.app (.con i : Tm [] Binary)
    (targetTerm i n (.app (.con 3) s))) (targetTerm i n (.app (.con 4) s))

def branch (i n : Nat) := targetTerm i n
  (.app (.app (.con i : Tm [] Binary) (.con 0)) (.con 0))

def target (n : Nat) := Tm.app (.app (.con 5 : Tm [] Binary) (branch 1 n)) (branch 2 n)

def instanceAt (n : Nat) : Problem := ⟨[Y],A,left,target n⟩

theorem print (i n : Nat) (t : Tm [] A) :
    read reflectVars (targetTerm i n t) = output i n (read reflectVars t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    exact congr (congrArg (binary i) (ih (.app (.con 3) t))) (ih (.app (.con 4) t))

def goal (i n : Nat) := output i n (binary i (.con 0) (.con 0))

theorem target_code (n : Nat) : nf (target n) = binary 5 (goal 1 n) (goal 2 n) :=
  congr (congrArg (binary 5) (print 1 n (.app (.app (.con 1 : Tm [] Binary) (.con 0)) (.con 0))))
    (print 2 n (.app (.app (.con 2 : Tm [] Binary) (.con 0)) (.con 0)))

theorem needs (n w : Nat) (σ : Sub [Y] []) (s : Solves (instanceAt n) σ)
    (l : Long (σ .vz)) (p : narrow w (σ .vz) = true) : n+1 ≤ w := by
  have h : nf (sub σ left) = nf (target n) := Conv.same_nf s
  rw [left_nf,target_code] at h
  generalize e : σ .vz = u at l h p
  cases l with
  | lam l =>
    rename_i t
    have z : ∀ b, read (input b 0) t = task b n 0 := by
      intro b
      unfold task
      change read (extend (sample (bin b)) reflectVars) t = _
      rw [word,bin]
      split
      · exact (Code.app.inj h).2.2
      · exact (Code.app.inj (Code.app.inj h).2.1).2.2
    have b := needed n 0 t l z w ((Bool.and_eq_true _ _).mp p).2
    omega

end Matching.Recall
