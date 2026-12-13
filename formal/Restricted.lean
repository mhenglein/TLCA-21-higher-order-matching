import Pruning

/-! Minimize among solutions satisfying an arbitrary given local
    bound. The atom and price cuts never leave this class. -/
namespace Matching.StretchWidth
open Visibility Interpolation

variable {P : Problem} {Γ Δ : Ctx} {a b : Ty} {k n : Nat} {σ : Candidate P}

def Smallest (P : Problem) (k : Nat) (σ : Candidate P) :=
  Solves P σ ∧ Fits k σ ∧ ∀ τ, Solves P τ → Fits k τ →
    heads (code (pack P.result σ)) ≤ heads (code (pack P.result τ))

theorem exists_min (p : Within P k) : ∃ σ, Smallest P k σ := by
  obtain ⟨σ,s,h⟩ := p
  suffices ∀ n, ∀ τ, Solves P τ → Fits k τ → heads (code (pack P.result τ)) ≤ n →
      ∃ ρ, Smallest P k ρ from this _ σ s h (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro τ _ _ u
    exact False.elim (Nat.not_lt_of_ge u (Tally.positive _))
  | succ n ih =>
    intro τ e l d
    by_cases h : ∃ ρ, Solves P ρ ∧ Fits k ρ ∧ heads (code (pack P.result ρ)) ≤ n
    · obtain ⟨ρ,q,v,g⟩ := h
      exact ih ρ q v g
    · refine ⟨τ,e,l,?_⟩
      intro ρ q v
      have z : ¬ heads (code (pack P.result ρ)) ≤ n := fun g => h ⟨ρ,q,v,g⟩
      exact Nat.le_trans d (Nat.lt_of_not_ge z)

theorem atom_limit (s : Smallest P k σ) :
    AtomPath.changes P.result.result (code (pack P.result σ)) ≤ AtomPath.fuel P := by
  apply (AtomPath.pack_improves P σ).2.2
  apply s.2.2 _ (AtomPath.cut_solution s.1)
  intro a x
  have g := AtomPath.alphabet (σ x) _ (fun _ h => h)
  exact ⟨((AtomPath.shape (σ x) _ g).1 (s.2.1 x).1).1,
    preserve ((atoms _ _).1 (s.2.1 x).1) (s.2.1 x).2⟩

theorem feed_le (τ : Sub Γ Δ) (v : Var Δ (domains Γ a))
    (h : AtomPath.changes a.result (code (feed τ (.var v))) ≤ n)
    (x : Var Γ b) : AtomPath.changes b.result (code (τ x)) ≤ n := by
  induction x generalizing a with
  | vz =>
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.max_le.mp h).2
  | @vs Γ b c x ih =>
    exact ih (a := c ⇒ a) (fun i => τ (.vs i)) v (Nat.max_le.mp h).1

theorem component (s : Smallest P k σ) (x : Var P.unknowns a) :
    AtomPath.changes a.result (code (σ x)) ≤ AtomPath.fuel P := by
  have h := feed_le (a := P.result) (fun i => ren shift (σ i))
    (.vz : Var [domains P.unknowns P.result] _) (atom_limit s) x
  rw [(AtomPath.same_profile _ _ _).2] at h
  exact h

theorem paid (s : Smallest P k σ) {w : Tally.Price} (free : Tally.FreeLeaves w) :
    Tally.mass w σ ≤ Tally.total w P.result (nf P.rhs) := by
  apply Nat.le_of_not_gt
  intro high
  have l : Tally.Normal σ := fun i => (s.2.1 i).1
  obtain ⟨bad,d,r⟩ := Tally.control w P σ l
  have e := Conv.same_nf s.1
  rw [e] at d
  obtain ⟨j,le,fresh⟩ := missing bad d
  have z := Tally.packed (w := w) (fun i => free i _) σ l j P.result
  have sol : Solves P (Tally.vary w (some j) σ) := conv_iff.mpr ((r j fresh).trans e)
  have ok : Fits k (Tally.vary w (some j) σ) := fun i =>
    ⟨Tally.shorter (fun a => free a _) σ l j i,
      preserve (varies w _ σ l i) (s.2.1 i).2⟩
  exact Nat.not_lt_of_ge (s.2.2 _ sol ok) ((z.2.2 (Nat.zero_le _) (by omega)).2 free)

theorem portion (w : Tally.Price) (τ : Sub Γ []) (x : Var Γ a) :
    Tally.count w closedRoles false (τ x) ≤ Tally.mass w τ := by
  induction x with
  | vz => exact Nat.le_add_left _ _
  | vs x ih => exact Nat.le_trans (ih (fun i => τ (.vs i))) (Nat.le_add_right _ _)

end Matching.StretchWidth
