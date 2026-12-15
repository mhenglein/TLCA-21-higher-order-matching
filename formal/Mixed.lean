import SortCut
import Reuse

/-! A type check in which *cycles* of costly edges are allowed.
    A costly ordinary edge must change the result atom. -/
namespace Matching.AtomPath

open Ground Visibility Reuse

variable {a b : Ty} {Γ : Ctx} {r : Roles Γ} {q : Bool} {P : Problem} {K : Nat}

def passes : Bool → Ty → Bool
  | _, .atom _ => true
  | true, a ⇒ b => passes false a && passes true b
  | false, a ⇒ b => (decide (a.order ≤ 2) || decide (a.result ≠ b.result)) &&
      (passes true a && passes false b)

def sorted (P : Problem) := P.unknowns.all (passes true)

def Good (r : Roles Γ) :=
  ∀ {a} (i : Var Γ a), r i = false → passes false a = true

def Small (r : Roles Γ) (e : Labels Γ) :=
  ∀ {a} (i : Var Γ a), e i ≤ 1 ∧ (r i = true → e i = 0)

theorem extGood (g : Good r) (h : q = false → passes false a = true) :
    Good (more (a := a) r q) := by
  intro b i
  cases i with
  | vz => exact h
  | vs i => exact g i

theorem extSmall {e : Labels Γ} (s : Small r e) :
    Small (more (a := a) r q) (addLabel e 0) := by
  intro b i
  cases i with
  | vz => exact ⟨Nat.zero_le _,fun _ => rfl⟩
  | vs i => exact s i

theorem hot (r : Roles Γ) :
    Small (more (a := a) r false) (addLabel zeroes 1) := by
  intro b i
  cases i with
  | vz => exact ⟨Nat.le_refl _,fun h => nomatch h⟩
  | vs i => exact ⟨Nat.zero_le _,fun _ => rfl⟩

theorem head_ok (t : Tm Γ a) (h : Head t) (g : Good r) :
    (fixed r t = false → passes false a = true) ∧
    ∀ e, Small r e → label t e ≤ 1 ∧ (fixed r t = true → label t e = 0) := by
  induction t with
  | var i => exact ⟨g i,fun _ s => s i⟩
  | con => exact ⟨(fun e => nomatch e),fun _ _ => ⟨Nat.zero_le _,fun _ => rfl⟩⟩
  | lam => cases h
  | app f t ih _ =>
    cases h with
    | app hf _ =>
      obtain ⟨z,y⟩ := ih hf g
      refine ⟨fun e => ?_,y⟩
      exact (Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _).mp (z e)).2).2

def Control (r : Roles Γ) (q : Bool) (t : Tm Γ a) (K : Nat) :=
  (∀ e, Small r e → tally t e ≤ changes a.result (code t)) ∧
  (changes a.result (code t) ≤ K → Limited K r q t)

theorem step (t : Tm Γ a) (g : Good r) (q : Bool) (K : Nat) :
    (Long t → (q = false → passes true a = true) → Control r q t K) ∧
    (Head t → Control r q t K) := by
  induction t generalizing q with
  | var | con =>
    exact ⟨fun _ _ => ⟨fun _ _ => Nat.zero_le _,fun _ => trivial⟩,
      fun _ => ⟨fun _ _ => Nat.zero_le _,fun _ => trivial⟩⟩
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro h p
    cases h with
    | lam l =>
      have z : q = false → passes false a = true ∧ passes true b = true :=
        fun e => (Bool.and_eq_true _ _).mp (p e)
      have u := (ih (extGood g (fun e => (z e).1)) q).1 l (fun e => (z e).2)
      refine ⟨fun e s => u.1 _ (extSmall s),fun le => ⟨?_,u.2 le⟩⟩
      intro eq
      subst q
      exact Nat.le_trans (u.1 _ (hot r)) le
  | @app Γ a b f t ihf iht =>
    have main : Head (.app f t) → Control r q (.app f t) K := by
      intro h
      cases h with
      | app hf ht =>
        obtain ⟨z,y⟩ := head_ok f hf g
        simp only [passes,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at z
        have u := (ihf g false).2 hf
        have v := (iht g (fixed r f)).1 ht (fun e => (z e).2.1)
        unfold Control
        simp only [tally,code,changes]
        constructor
        · intro e s
          have fee : tick a (label f e) ≤ gap b.result a.result := by
            unfold tick
            split
            · exact Nat.zero_le _
            · next k =>
              cases eq : fixed r f with
              | true => rw [(y e s).2 eq]; exact Nat.zero_le _
              | false =>
                have ne := (z eq).1.resolve_left k
                rw [gap,ite_eq_right (Ne.symm ne)]
                exact (y e s).1
          exact Nat.max_le.mpr ⟨Nat.le_trans (u.1 e s) (Nat.le_max_left _ _),
            Nat.le_trans (Nat.add_le_add fee (v.1 e s)) (Nat.le_max_right _ _)⟩
        · intro le
          obtain ⟨l,w⟩ := Nat.max_le.mp le
          exact ⟨u.2 l,v.2 (Nat.le_trans (Nat.le_add_left _ _) w)⟩
    refine ⟨?_,main⟩
    intro l _
    cases l with
    | base h => exact main h

theorem covers (p : sorted P = true) (s : Solvable P) : HasBound P (fuel P) := by
  obtain ⟨σ,e,w⟩ := coverage s
  refine ⟨σ,e,?_⟩
  intro a i
  obtain ⟨l,u,z⟩ := w i
  have m := List.all_eq_true.mp p a i.mem
  have g : Good closedRoles := by intro _ x; cases x
  exact ⟨l,u,((step _ g false (fuel P)).1 l (fun _ => m)).2
    (Nat.le_trans (Nat.le_add_left _ _) z)⟩

def solveSorted (P : Problem) := decideWith P (fuel P)

theorem solveSorted_iff (p : sorted P = true) :
    solveSorted P = true ↔ Solvable P := decideWith_iff (covers p)

end Matching.AtomPath
