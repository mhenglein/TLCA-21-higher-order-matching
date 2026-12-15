import LoftRankLane

namespace Matching.Loft.Rank

open Side (Select prefixCount Offers idle)

/-- Every variable of rank at least r was present at the start of
the prefix. Lower-rank binders do not invalidate this invariant. -/
def Fixed (r : Nat) (ρ : Ren Δ Γ) :=
  ∀ {a} (j : Var Γ a), r ≤ a.order → ∃ i, ρ i = j

variable {Γ Δ : Ctx} {a b : Ty} {ρ : Ren Δ Γ} {r n : Nat} {x : Tm Γ a}
  {t : Tm Γ b} {A : Sig} {rs : List Nat}

theorem Fixed.enter (h : Fixed r ρ) (s : a.order < r) :
    Fixed r (fun j => Var.vs (b := a) (ρ j)) := by
  intro _ j g
  cases j with
  | vz => exact False.elim (Nat.not_le_of_lt s g)
  | vs j =>
    obtain ⟨i,e⟩ := h j g
    exact ⟨i,congrArg Var.vs e⟩

theorem lift_along (p : Select x t) (v : Along Δ ρ x n) : Along Δ ρ t n := by
  induction p with
  | right => exact .right v
  | left _ _ ih => exact .left ih

theorem Lane.low_count (p : Lane t rs) (s : r ≤ 3) : prefixCount r rs = 0 := by
  induction p with
  | done => rfl
  | lam _ ih | low _ _ _ ih => exact ih
  | rigid _ g | call _ _ g => rw [prefixCount,ite_eq_left (Nat.lt_of_le_of_lt s g)]

/-- Split the same path into literal edits and calls to variables
already in scope. Both traces stop just before the first larger rank. -/
theorem Lane.split (p : Lane t rs) (s : 3 < r) (w : b.order ≤ r)
    (l : Long t) (g : Uses A t) (h : Fixed r ρ) :
    ∃ n m, prefixCount r rs = n + m ∧ Offers A r n t ∧ Along Δ ρ t m := by
  induction p with
  | done => exact ⟨0,0,rfl,idle _ _ _,.stop _ _⟩
  | lam _ ih =>
    cases l with
    | lam k =>
      obtain ⟨u,v⟩ := Nat.max_le.mp w
      obtain ⟨_,_,e,o,a⟩ := ih v k g (h.enter u)
      exact ⟨_,_,e,o.enter u,.lam a⟩
  | low k d _ ih =>
    obtain ⟨v,u⟩ := k.terms (Visit.ends (q := false) l) g
    obtain ⟨_,_,e,o,a⟩ := ih (by omega) v u h
    exact ⟨_,_,e,o.next k l g,lift_along k a⟩
  | rigid k d c _ ih =>
    rw [prefixCount]
    split
    · exact ⟨0,0,rfl,idle _ _ _,.stop _ _⟩
    · next b =>
      have j := k.rank
      obtain ⟨v,u⟩ := k.terms (Visit.ends (q := false) l) g
      obtain ⟨n,m,e,o,a⟩ := ih (by omega) v u h
      split
      · next eq =>
        obtain ⟨_,z,y⟩ := k.carry (Visit.ends (q := false) l) g o
        exact ⟨n+1,m,by omega,z.pay y ⟨d,.inl c⟩ l g (Nat.le_of_eq eq.symm),lift_along k a⟩
      · exact ⟨_,_,e,o.next k l g,lift_along k a⟩
  | @call Γ i a rs k j x v u _ _ ih =>
    rw [prefixCount]
    split
    · exact ⟨0,0,rfl,idle _ _ _,.stop _ _⟩
    · next b =>
      have p : Select x (.app (.var j) x) := .right (Nat.zero_le _)
      have d := (Nat.max_le.mp (Nat.le_of_not_gt b)).1
      obtain ⟨y,f⟩ := p.terms (Visit.ends (q := false) l) g
      obtain ⟨n,m,e,o,q⟩ := ih (Nat.le_of_succ_le d) y f h
      split
      · next eq =>
        obtain ⟨z,rfl⟩ := h j (Nat.le_of_eq eq.symm)
        exact ⟨n,m+1,by omega,o.next p l g,.call z v u q⟩
      · exact ⟨n,m,e,o.next p l g,.right q⟩

end Matching.Loft.Rank
