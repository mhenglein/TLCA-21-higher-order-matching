import OrderWordBlocks

/-! Identifying a permutation using positive tests of F a alone. -/
namespace Matching.OrderWord

variable {I : Type}

def numeral (_ : Nat) := Nat
def zero : (a : Ty) → Val numeral a
  | .atom _ => (0 : Nat)
  | .arr _ b => fun _ => zero b

def numbers : Constants numeral
  | .arr (.atom 0) (.atom 0), 2 => Nat.succ
  | a, _ => zero a

def countAt [DecidableEq I] (i j : I) := if j = i then mark else idTm

theorem count [DecidableEq I] (l : List I) (i : I) :
    eval numbers nilEnv (run (countAt i) l leaf) = l.count i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.count_cons,run,eval,ih]
    by_cases e : j = i
    · subst j; simp only [countAt,ite_true,BEq.rfl]; rfl
    · simp only [countAt,beq_iff_eq,e,ite_false]; rfl

theorem single_test [DecidableEq I] (l : List I) (i : I) (p : l.Nodup) (u : i ∈ l) :
    Conv (run (countAt i) l leaf) goal := by
  induction l with
  | nil => cases u
  | cons j l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp p
    rw [run]
    by_cases e : j = i
    · subst j
      have x : run (countAt i) l leaf = run (fun _ => idTm) l leaf := by
        clear ih b p u
        induction l with
        | nil => rfl
        | cons j l h =>
          simp only [List.mem_cons,not_or] at a
          simp only [run,countAt,ite_eq_right (Ne.symm a.1)]
          exact congrArg _ (h a.2)
      rw [x]
      exact Conv.app (by simp only [countAt,ite_true]; exact .refl _) (unchanged l leaf)
    · rw [countAt,ite_eq_right e]
      exact (Conv.beta _ _).trans (ih b ((List.mem_cons.mp u).resolve_left (Ne.symm e)))

def Pass (l v : List I) :=
  ∀ x, Legal x → Conv (run x l leaf) goal → Conv (run x v leaf) goal

def sweep [DecidableEq I] (i j : I) : Tm [] D :=
  if j = i then top else bottom

theorem override [DecidableEq I] (i : I) (x : I → Tm [] D) (l : List I) (p : i ∉ l) :
    Conv (run (fun j => if j = i then idTm else x j) (i :: l) leaf) (run x l leaf) := by
  have s : run (fun j => if j = i then idTm else x j) l leaf = run x l leaf := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.mem_cons,not_or] at p
      simp only [run,ite_eq_right (Ne.symm p.1),ih p.2]
  simp only [run,ite_true,s]
  exact Conv.beta _ _

theorem recover [DecidableEq I] {l v : List I} (nd : l.Nodup)
    (ct : ∀ i, l.count i = v.count i) (p : Pass l v) : l = v := by
  induction l generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons j v => have := ct j; simp at this
  | cons i l ih =>
    cases v with
    | nil => have := ct i; simp at this
    | cons j v =>
      have u : Legal (sweep i) := by
        intro k
        unfold sweep
        split
        · exact .inr (.inr (.inr rfl))
        · exact .inr (.inr (.inl rfl))
      have y := p (sweep i) u (by simp only [run,sweep,ite_true]; exact conv_iff.mpr rfl)
      have e : j = i := by
        apply Decidable.byContradiction
        intro q
        simp only [run,sweep,ite_eq_right q] at y
        exact Bool.false_ne_true (y.semantic bits nilEnv)
      subst j
      have u (k : I) : l.count k = v.count k := by
        have := ct k
        simp only [List.count_cons] at this
        exact Nat.add_right_cancel this
      obtain ⟨a,b⟩ := List.nodup_cons.mp nd
      have z : i ∉ v := List.count_eq_zero.mp ((u i).symm.trans (List.count_eq_zero.mpr a))
      apply congrArg (List.cons i)
      apply ih b u
      intro x hx g
      refine (override i x v z).symm.trans (p _ ?_ ((override i x l a).trans g))
      intro j
      dsimp only
      split
      · exact .inl rfl
      · exact hx j

theorem identify {l v : List I} (nd : l.Nodup) (all : ∀ i, i ∈ l) (p : Pass l v) : v = l := by
  classical
  apply Eq.symm
  apply recover nd _ p
  intro i
  rw [nd.count,ite_eq_left (all i),← count]
  have u : Legal (countAt i) := by
    intro k
    unfold countAt
    split
    · exact .inr (.inl rfl)
    · exact .inl rfl
  exact ((p (countAt i) u (single_test _ _ nd (all i))).semantic numbers nilEnv).symm

end Matching.OrderWord
