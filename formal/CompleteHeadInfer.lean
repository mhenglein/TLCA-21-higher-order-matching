import CompleteHeadScan
import Fourth

namespace Matching.CompleteHead
open Visibility

variable {P : Problem} {Γ : Ctx} {a b : Ty} {K : Sig} {R : Fees}

def suggestion (t : Tm Γ b) (key : Position) (a : Ty) : Tm [] a :=
  (scan a key t).getD (spare [] a)

theorem suggested {t : Tm Γ b} (l : Long t) (key : Position) (a : Ty) :
    Clean K true (suggestion t key a) := by
  have h := scan_good (K := K) ((ready _).1 l) a key
  unfold suggestion
  cases e : scan a key t with
  | none => exact clean_spare _ _ _ _
  | some u => exact h _ e

def rankOK (R : Fees) : Bool → Ty → Bool
  | _, .atom _ => true
  | true, a ⇒ b => rankOK R false a && rankOK R true b
  | false, a ⇒ b => decide (weight R a ≤ R.rank b.result) && rankOK R true a && rankOK R false b

theorem rank_iff (q : Bool) : rankOK R q a = true ↔ allowed R q a := by
  induction a generalizing q with
  | atom => simp [rankOK,allowed]
  | arr _ _ ih iu =>
    cases q <;> simp [rankOK,allowed,ih,iu,and_assoc,weight]
    exact fun _ _ => ⟨of_decide_eq_true,decide_eq_true⟩

/-- Every directly supplied argument of a marked parameter admits
the ordinary rank. Paying for its outer lambdas may require a mark. -/
def domains (R : Fees) : Ty → Bool
  | .atom _ => true
  | a ⇒ b => rankOK R true a && domains R b

def feasible (R : Fees) : Ty → Bool
  | .atom _ => true
  | a ⇒ b => domains R a && feasible R b

def Paid (R : Fees) (a : Ty) (n : Nat) :=
  domains R a = true ∧ (n = 0 → allowed R false a)

theorem free {n : Nat} (h : allowed R false a) : Paid R a n := by
  refine ⟨?_,fun _ => h⟩
  induction a with
  | atom => rfl
  | arr _ _ _ ih => exact (Bool.and_eq_true _ _).mpr ⟨(rank_iff _).mpr h.2.1,ih h.2.2⟩

def Budgeted (R : Fees) : (a : Ty) → Plan a → Prop
  | .atom _, _ => True
  | a ⇒ b, p => Paid R a (marked p.1) ∧ Budgeted R b p.2

def derive (R : Fees) (t : Tm Γ b) (i : Nat) : (a : Ty) → Nat → Plan a
  | .atom _, _ => ()
  | a ⇒ c, j =>
    (if rankOK R false a then none else some (suggestion t (i,j) a), derive R t i c (j+1))

def proposal (P : Problem) (R : Fees) : Plans P.unknowns :=
  fun {a} x => derive R (Exposure.normal P.lhs) x.level a 0

theorem valid_derive {t : Tm Γ b} (l : Long t) (i j : Nat) :
    Valid K a (derive R t i a j) := by
  induction a generalizing j with
  | atom => trivial
  | arr a c _ ih =>
    rw [Valid,derive]
    refine ⟨?_,ih _⟩
    dsimp only
    split
    · exact suitable_none
    · intro v e
      cases e
      exact suggested l _ _

theorem good (P : Problem) (R : Fees) : GoodPlans P.alphabet (proposal P R) :=
  fun _ => valid_derive (Exposure.correct P.lhs).2 _ _

theorem funded (t : Tm Γ b) (i j : Nat) (h : feasible R a = true) :
    Budgeted R a (derive R t i a j) := by
  induction a generalizing j with
  | atom => trivial
  | arr a c _ ih =>
    obtain ⟨d,u⟩ := (Bool.and_eq_true _ _).mp h
    rw [Budgeted,derive]
    refine ⟨⟨d,?_⟩,ih _ u⟩
    dsimp only
    split
    · next eq => exact fun _ => (rank_iff _).mp eq
    · intro e; cases e

theorem sixth (h : a.order ≤ 6) : feasible (countFunctions (fun _ => 0)) a = true := by
  have dom (a : Ty) (h : a.order ≤ 5) : domains (countFunctions (fun _ => 0)) a = true := by
    induction a with
    | atom => rfl
    | arr a b _ ih =>
      obtain ⟨v,w⟩ := Nat.max_le.mp h
      exact (Bool.and_eq_true _ _).mpr ⟨(rank_iff _).mpr ((fourth_rank a).1 (by omega)),ih w⟩
  induction a with
  | atom => rfl
  | arr a b _ ih =>
    obtain ⟨v,w⟩ := Nat.max_le.mp h
    exact (Bool.and_eq_true _ _).mpr ⟨dom _ (by omega),ih w⟩

end Matching.CompleteHead
