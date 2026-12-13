import Forced

namespace Matching.Counting
open Examples Interpolation

def eta (i : Nat) : Tm Γ D := .lam (.app (.con i) (.var .vz))

def tester (i : Nat) : Tm Γ H :=
  .lam (.app (.app (.con i : Tm _ Binary) (.app (.var .vz) (eta 3)))
    (.app (.var .vz) (eta 4)))

def left : Tm [Y] A :=
  .app (.app (.con 5 : Tm _ Binary) (.app (.var .vz) (tester 1)))
    (.app (.var .vz) (tester 2))

def rightPart (i : Nat) : Nat → Tm [] A
  | 0 => .con 0
  | n+1 => .app (.app (.con i : Tm [] Binary) (.app (.con 3) (rightPart i n)))
      (.app (.con 4) (rightPart i n))

def right (n : Nat) : Tm [] A :=
  .app (.app (.con 5 : Tm [] Binary) (rightPart 1 n)) (rightPart 2 n)

def tests (n : Nat) : Problem := ⟨[Y],A,left,right n⟩

def answer (n : Nat) : Tm [] Y := .lam (chain n 0)

def packed (n : Nat) := pack A (push (answer n) empty)

theorem left_long : Long left := by
  have etaLong (i : Nat) : Long (eta (Γ := R :: [Y]) i) :=
    .lam (.base (.app (.con _) (.base (.var _))))
  have test (i : Nat) : Long (tester (Γ := [Y]) i) :=
    .lam (.base (.app (.app (.con _) (.base (.app (.var _) (etaLong 3)))) (.base (.app (.var _) (etaLong 4)))))
  exact .base (.app (.app (.con _) (.base (.app (.var _) (test 1))))
    (.base (.app (.var _) (test 2))))

theorem part_long (i n : Nat) : Long (rightPart i n) := by
  induction n with
  | zero => exact .base (.con _)
  | succ n ih =>
    exact .base (.app (.app (.con _) (.base (.app (.con _) ih)))
      (.base (.app (.con _) ih)))

theorem right_long (n : Nat) : Long (right n) :=
  .base (.app (.app (.con _) (part_long 1 n)) (part_long 2 n))

theorem part_code (i n : Nat) : code (rightPart i n) = tree i n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rightPart,code,tree,binary,unary,ih]

theorem right_nf (n : Nat) : nf (right n) = binary 5 (tree 1 n) (tree 2 n) := by
  have p (i k : Nat) : read reflectVars (rightPart i k) = tree i k := by
    induction k with
    | zero => rfl
    | succ m ih =>
      change binary i (unary 3 (read reflectVars (rightPart i m)))
        (unary 4 (read reflectVars (rightPart i m))) = _
      rw [ih]; rfl
  change binary 5 (read reflectVars (rightPart 1 n)) (read reflectVars (rightPart 2 n)) = _
  rw [p,p]

theorem left_nf (σ : Sub [Y] []) : nf (sub σ left) =
    binary 5 (eval rigid reflectVars (σ .vz) (sample 1) 0)
      (eval rigid reflectVars (σ .vz) (sample 2) 0) := by rfl

theorem pair_eq (f : Code → Code → Code) {x y z w : Code}
    (a : x = z) (b : y = w) : f x y = f z w := by rw [a,b]

theorem chain_runs (n j i : Nat) (e : Assignment Tree (stack j))
    (x : e (mainVar j) = sample i) : read e (chain n j) = tree i n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [chain,main_read i _ _ x]
    have step (q : Nat) :
        read (extend (rigid D q) e) (.app (.var .vz) (chain n (j+1))) =
          unary q (tree i n) := by
      have r := ih (j+1) (extend (rigid D q) e) x
      exact congrArg (unary q) r
    exact pair_eq (binary i) (step 3) (step 4)

theorem solves (n : Nat) : Solves (tests n) (push (answer n) empty) := by
  apply conv_iff.mpr
  change nf (sub (push (answer n) empty) left) = nf (right n)
  rw [left_nf,right_nf]
  exact pair_eq (binary 5) (chain_runs n 0 1 _ (env_main 1 0))
    (chain_runs n 0 2 _ (env_main 2 0))

theorem forced (n : Nat) (σ : Sub [Y] []) (l : Long (σ .vz))
    (p : Solves (tests n) σ) : σ .vz = answer n := by
  have h : nf (sub σ left) = nf (right n) := Conv.same_nf p
  rw [left_nf,right_nf] at h
  generalize eq : σ .vz = u at l h ⊢
  cases l with
  | lam l =>
    rename_i v
    exact congrArg Tm.lam (force n 0 v l (Code.app.inj (Code.app.inj h).2.1).2.2
      (Code.app.inj h).2.2)

/-- The goal has no binders. The restriction on the solution is precisely
    the canonical form in the longer manuscript's Proposition 5. -/
theorem unique (n : Nat) (t : Tm [] ((Y ⇒ A) ⇒ A)) :
    Canonical [Y] A t ∧ Interpolates (tests n) t ↔ t = packed n := by
  constructor
  · rintro ⟨⟨σ,rfl,l⟩,h⟩
    have z := forced n σ (l .vz) ((unpack left σ).symm.trans h)
    have eq : @σ = @push [] [] Y (answer n) empty := by
      funext _ i
      cases i with
      | vz => exact z
      | vs i => cases i
    rw [eq]; rfl
  · rintro rfl
    refine ⟨⟨push (answer n) empty,rfl,?_⟩,(unpack left _).trans (solves n)⟩
    intro b i
    cases i with
    | vz => exact .lam (chain_long _ _)
    | vs i => cases i

end Matching.Counting
