import CompleteHeadInfer

namespace Matching.CompleteHead
open Visibility

variable {P : Problem} {Γ : Ctx} {a b : Ty} {R : Fees} {q : Bool} {r : Roles Γ}
  {u : Labels Γ} {k d n m : Nat}

def Context (P : Problem) (R : Fees) (r : Roles Γ) (u : Labels Γ) :=
  Γ ⊆ P.palette ∧ ∀ {a} (x : Var Γ a), r x = false → Paid R a (marked (u x))

theorem enter {s : Slot a} (h : Context P R r u) (v : a ∈ P.palette)
    (g : q = false → Paid R a (marked s)) : Context P R (more r q) (add u s) := by
  constructor
  · intro _ i
    rcases List.mem_cons.mp i with rfl | i
    · exact v
    · exact h.1 i
  · intro _ x
    cases x with
    | vz => exact g
    | vs i => exact h.2 i

def fuel (P : Problem) (R : Fees) (k d n : Nat) := (k - d + n) * largest P R

def Spent (P : Problem) (R : Fees) (k d n : Nat) (r : Roles Γ) (q : Bool) (t : Tm Γ a) :=
  let v := (prune (some k) r q d t).1
  Long v ∧ Uses P.alphabet v ∧ cost R v ≤ fuel P R k d n + weight R a

def Stem (P : Problem) (R : Fees) (k d : Nat) (r : Roles Γ) (u : Labels Γ) (t : Tm Γ a) :=
  let v := (prune (some k) r false d t).2
  a ∈ P.palette ∧ (fixed r t = false → Paid R a (count u t)) ∧
    Head v ∧ Uses P.alphabet v ∧ cost R v ≤ fuel P R k d (count u t) + R.rank a.result

theorem stop {i : Nat} {t : Tm Γ (.atom i)} (h : Head t)
    (le : d ≤ k) (q : Bool)
    (step : next d (fixed r t) ≤ k → Stem P R k d r u t) :
    Spent P R k d (count u t) r q t := by
  unfold Spent
  rw [at_base h]
  split
  · exact ⟨.base (.con _),Or.inr ⟨_,rfl,rfl⟩,Nat.zero_le _⟩
  · next ne =>
    have can : next d (fixed r t) ≤ k := by
      unfold next
      split
      · next yes =>
        have different : k ≠ d := fun e => ne ⟨yes,congrArg some e⟩
        omega
      · exact le
    obtain ⟨_,_,l,g,p⟩ := step can
    exact ⟨.base l,g,by simpa only [weight,arity,Nat.zero_add] using p⟩

theorem spend_lam {t : Tm (a :: Γ) b} (h : Spent P R k d n (more r q) q t) :
    Spent P R k d n r q (.lam t) := by
  obtain ⟨l,g,p⟩ := h
  refine ⟨Long.lam l,g,?_⟩
  change cost R (prune (some k) (more r q) q d t).1 + R.fee a ≤
    fuel P R k d n + (arity R b + R.fee a + R.rank b.result)
  refine Nat.le_trans (Nat.add_le_add_right p (R.fee a)) ?_
  unfold weight
  omega

theorem payment (le : next d q ≤ k) (v : a ∈ P.palette)
    (h : q = false → Paid R (a ⇒ b) n) :
    fuel P R k (next d q) m + weight R a ≤ fuel P R k d (n+m) + R.rank b.result := by
  cases n with
  | zero =>
    have z := child_bound le v (fun e => (h e).2 rfl)
    unfold fuel
    rw [Nat.zero_add,Nat.add_mul,Nat.add_mul]
    omega
  | succ n =>
    have t : k - next d q + m + 1 ≤ k - d + (n+1+m) := by
      unfold next
      split <;> omega
    have p := Nat.mul_le_mul_right (largest P R) t
    rw [Nat.succ_mul] at p
    exact Nat.le_trans (Nat.add_le_add_left (weight_le _ v) _) (Nat.le_trans p (Nat.le_add_right _ _))

theorem paid_tail (h : Paid R (a ⇒ b) n) (m : Nat) : Paid R b (n+m) := by
  refine ⟨((Bool.and_eq_true _ _).mp h.1).2,fun e => (h.2 (by omega)).2.2⟩

theorem paid_arg (h : Paid R (a ⇒ b) n) : allowed R true a :=
  (rank_iff true).mp ((Bool.and_eq_true _ _).mp h.1).1

theorem combine {f : Tm Γ (a ⇒ b)} {t : Tm Γ a} (w : Stem P R k d r u f)
    (le : next d (fixed r f) ≤ k) (g : Spent P R k (next d (fixed r f)) (count u t) r (fixed r f) t) :
    Stem P R k d r u (.app f t) := by
  obtain ⟨v,h,l,y,z⟩ := w
  obtain ⟨ma,mb⟩ := palette_closed v
  obtain ⟨s,p,c⟩ := g
  refine ⟨mb,fun e => paid_tail (h e) _,.app l s,⟨y,p⟩,Nat.max_le.mpr ⟨?_,?_⟩⟩
  · apply Nat.le_trans z
    apply Nat.add_le_add_right
    unfold fuel
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  · exact Nat.le_trans c (payment le ma h)

end Matching.CompleteHead
