import AtomPath

namespace Matching.AtomPath

variable {Γ : Ctx} {a b : Ty} {P : Problem} {n : Nat} {K : Sig}

theorem spare_code (Γ : Ctx) (a : Ty) :
    changes a.result (code (spare Γ a)) = 0 ∧ Long (spare Γ a) ∧ Uses K (spare Γ a) := by
  induction a generalizing Γ with
  | atom i => exact ⟨rfl,.base (.con _),Or.inr ⟨i,rfl,rfl⟩⟩
  | arr a b _ ih =>
    obtain ⟨d,l,g⟩ := ih (a :: Γ)
    exact ⟨d,.lam l,g⟩

theorem bounded (t : Tm Γ a) (n : Nat) : changes a.result (code (cut t n)) ≤ n := by
  induction t generalizing n with
  | var | con =>
    cases n
    · rw [cut,(spare_code (K := []) _ _).1]; exact Nat.zero_le _
    · exact Nat.zero_le _
  | lam t ih =>
    cases n
    · rw [cut,(spare_code (K := []) _ _).1]; exact Nat.zero_le _
    · exact ih _
  | @app Γ a b f t ihf iht =>
    cases n with
    | zero => rw [cut,(spare_code (K := []) _ _).1]; exact Nat.zero_le _
    | succ n =>
      rw [cut,code,changes]
      refine Nat.max_le.mpr ⟨ihf _,?_⟩
      have e : gap b.result a.result ≤ n+1 := by unfold gap; split <;> omega
      have p := iht (n+1-gap b.result a.result)
      omega

theorem shape (t : Tm Γ a) (n : Nat) (g : Uses K t) :
    (Long t → Long (cut t n) ∧ Uses K (cut t n)) ∧
    (Head t → 0 < n → Head (cut t n) ∧ Uses K (cut t n)) := by
  induction t generalizing n with
  | var | con =>
    cases n with
    | zero => exact ⟨fun _ => (spare_code _ _).2,fun _ p => False.elim (Nat.lt_irrefl _ p)⟩
    | succ => exact ⟨fun h => ⟨h,g⟩,fun h _ => ⟨h,g⟩⟩
  | lam t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro h
    cases n with
    | zero => exact (spare_code _ _).2
    | succ n =>
      cases h with
      | lam h =>
        obtain ⟨l,u⟩ := (ih (n+1) g).1 h
        exact ⟨.lam l,u⟩
  | @app Γ a b f t ihf iht =>
    cases n with
    | zero => exact ⟨fun _ => (spare_code _ _).2,fun _ p => False.elim (Nat.lt_irrefl _ p)⟩
    | succ n =>
      have z : Head (.app f t) → Head (cut (.app f t) (n+1)) ∧ Uses K (cut (.app f t) (n+1)) := by
        intro h
        cases h with
        | app hf ht =>
          obtain ⟨l,u⟩ := (ihf (n+1) g.1).2 hf (Nat.zero_lt_succ _)
          obtain ⟨m,v⟩ := (iht (n+1-gap b.result a.result) g.2).1 ht
          exact ⟨.app l m,u,v⟩
      refine ⟨?_,fun h _ => z h⟩
      intro h
      cases h with
      | base h => exact ⟨.base (z h).1,(z h).2⟩

def fuel (P : Problem) := changes P.result.result (nf P.rhs) + 1

def chosen (P : Problem) (σ : Candidate P) : Candidate P :=
  fun {a} x => cut (σ x) (fuel P - gap P.result.result a.result)

theorem cut_solution {σ : Candidate P} (s : Solves P σ) : Solves P (chosen P σ) := by
  let e : Assignment Tree P.unknowns := fun i => eval rigid reflectVars (σ i)
  let f : Assignment Tree P.unknowns := fun i => eval rigid reflectVars (chosen P σ i)
  have h : Env P.result.result (fuel P) e f := by
    intro a i
    exact fundamental (σ i) true reflectVars reflectVars (by intro _ x; cases x) (Nat.le_refl _)
  have z := fundamental P.lhs false e f h (Nat.le_refl _)
  have q := (view P.result).1 _ _ _ z 0
  have step : changes P.result.result (nf (sub σ P.lhs)) < fuel P := by
    rw [s.same_nf]
    exact Nat.lt_succ_self _
  have eq : nf (sub σ P.lhs) = nf (sub (chosen P σ) P.lhs) := by
    unfold nf at step ⊢
    rw [eval_sub] at step
    rw [eval_sub,eval_sub]
    exact q step
  exact conv_iff.mpr (eq.symm.trans s.same_nf)

theorem coverage (s : Solvable P) :
    ∃ σ, Solves P σ ∧ ∀ {a} (x : Var P.unknowns a),
      Long (σ x) ∧ Uses P.alphabet (σ x) ∧
      gap P.result.result a.result + changes a.result (code (σ x)) ≤ fuel P := by
  obtain ⟨_,p⟩ := (eventually P).mp s
  obtain ⟨σ,e,g⟩ := search_iff.mp p
  refine ⟨_,cut_solution e,?_⟩
  intro a i
  obtain ⟨l,h,_⟩ := g i
  obtain ⟨u,v⟩ := (shape (σ i) (fuel P - gap P.result.result a.result) h).1 l
  refine ⟨u,v,?_⟩
  have q : gap P.result.result a.result ≤ fuel P := by unfold gap fuel; split <;> omega
  have b := bounded (σ i) (fuel P - gap P.result.result a.result)
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _) b) (Nat.le_of_eq (Nat.add_sub_of_le q))

end Matching.AtomPath
