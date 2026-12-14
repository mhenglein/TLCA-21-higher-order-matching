import AdvWorld

/-! Two positive tests force a single uniform projection on all
positive Church numerals. No bound on the body or its auxiliary types. -/
namespace Matching.Adversary.Powers

open Trim

variable {J : Type} {Γ : Ctx}

abbrev AssignmentList (J : Type) (Γ : Ctx) := Point J → Sub Γ []

def Regular (s : AssignmentList J Γ) :=
  ∀ {a} (j : Var Γ a), Good a (fun x _ => eval dark nil (s x j))

theorem polynomial (s : AssignmentList J Γ) (h : Regular s) (t : Tm Γ C) :
    (∀ x, observe (sub (s x) t) = none) ∨
    ∃ p, ∀ x, observe (sub (s x) t) = some (weight p x) := by
  have v := good_term t (fun x _ {_} j => eval dark nil (s x j)) h
  have r : Ground (fun x e =>
      eval dark (fun j => eval dark nil (s x j)) t up (e 0)) :=
    v id _ next_good id _ (coordinate 0)
  rcases r with k | ⟨j,p,k⟩
  · left
    intro x
    rw [observe,eval_sub]
    exact k x (fun _ => some 0)
  · right
    refine ⟨p,?_⟩
    intro x
    rw [observe,eval_sub]
    exact (k x (fun _ => some 0)).trans (by simp [offset])

theorem monomial (s : AssignmentList J Γ) (h : Regular s) (t : Tm Γ C)
    (p : Conv (sub (s ones) t) one) :
    ∃ js, ∀ x, Conv (sub (s x) t) (numeral (product js x)) := by
  have a : observe (sub (s ones) t) = some 1 := recognize.mpr p
  rcases polynomial s h t with k | ⟨q,k⟩
  · rw [k] at a; cases a
  · have b := Option.some.inj ((k ones).symm.trans a)
    obtain ⟨js,r⟩ := one_weight b
    exact ⟨js,fun x => recognize.mp ((k x).trans (congrArg some (r x)))⟩

theorem projection (s : AssignmentList J Γ) (h : Regular s) (t : Tm Γ C)
    (p : Conv (sub (s ones) t) one) (q : Conv (sub (s twos) t) two) :
    ∃ j, ∀ x, Conv (sub (s x) t) (numeral (x j + 1)) := by
  obtain ⟨js,h⟩ := monomial s h t p
  have e : observe (sub (s twos) t) = some 2 := recognize.mpr q
  obtain ⟨j,rfl⟩ := unique (Option.some.inj ((recognize.mpr (h twos)).symm.trans e))
  exact ⟨j,fun x => by simpa [product] using h x⟩

def vector : Nat → Ctx
  | 0 => []
  | n+1 => C :: vector n

def actual : {n : Nat} → AssignmentList (Fin n) (vector n)
  | 0, _ => empty
  | n+1, x => push (numeral (x 0 + 1)) (actual (n := n) (fun i => x i.succ))

theorem vector_type (n : Nat) {a : Ty} (j : Var (vector n) a) : a = C := by
  induction n with
  | zero => cases j
  | succ n ih =>
    cases j with
    | vz => rfl
    | vs j => exact ih j

theorem vector_read (n : Nat) (j : Var (vector n) C) :
    ∃ i : Fin n, ∀ x, actual x j = numeral (x i + 1) := by
  induction n with
  | zero => cases j
  | succ n ih =>
    cases j with
    | vz => exact ⟨0,fun _ => rfl⟩
    | vs j =>
      obtain ⟨i,h⟩ := ih j
      exact ⟨i.succ,fun x => h (fun j => x j.succ)⟩

theorem actual_good (n : Nat) : Regular (actual (n := n)) := by
  intro a j
  have e := vector_type n j
  subst a
  obtain ⟨i,w⟩ := vector_read n j
  have k (m : Nat) : eval dark nil (numeral m) = count m :=
    funext fun f => funext (eval_numeral dark nil m f)
  simp only [w,k]
  exact numeral_good i

/-- For any arity, the same position is selected on the whole infinite
positive grid. Constants and higher-order subterms are allowed. -/
theorem calibrated {n : Nat} (t : Tm (vector n) C) :
    (Conv (sub (actual ones) t) one ∧ Conv (sub (actual twos) t) two) ↔
    ∃ i : Fin n, ∀ x, Conv (sub (actual x) t) (numeral (x i + 1)) := by
  constructor
  · exact fun ⟨p,q⟩ => projection actual (actual_good n) t p q
  · rintro ⟨i,h⟩
    exact ⟨h ones,h twos⟩

end Matching.Adversary.Powers
