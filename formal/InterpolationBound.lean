import Expense
import Probes

/-! A sufficient all-order combinatorial statement, phrased using only
    one closed term at a time. Each test applies that term to fixed
    arguments and demands a target subtree in a bounded open context. -/
namespace Matching.Positive

open Ground

variable {Γ : Ctx} {P : Problem} {n : Nat}

def SuiteBound (P : Problem) (a : Ty) (n : Nat) :=
  ∀ t : Tm [] a, Long t → Uses P.alphabet t →
    ∀ ps : List (Probe a), PositiveSuite (frame P.rhs) t ps →
    ∃ u : Tm [] a, Long u ∧ Uses P.alphabet u ∧ expense u ≤ n ∧ Passes t u ps

theorem one {a : Ty} (h : SuiteBound P a n) {t : Tm [] a}
    (l : Long t) (g : Uses P.alphabet t) :
    ∃ u : Tm [] a, Long u ∧ Uses P.alphabet u ∧ expense u ≤ n ∧
        Preserves (frame P.rhs) a [] ((frame P.rhs).denote t) ((frame P.rhs).denote u) := by
  obtain ⟨ps,d,w⟩ := finite_tests (frame P.rhs) t
  obtain ⟨u,q,p,v,e⟩ := h t l g _ d
  exact ⟨u,q,p,v,w u e⟩

theorem many (h : ∀ a ∈ Γ, SuiteBound P a n) (σ : Sub Γ [])
    (g : ∀ {a} (i : Var Γ a), Long (σ i) ∧ Uses P.alphabet (σ i)) :
    ∃ τ : Sub Γ [], (∀ {a} (i : Var Γ a),
      Long (τ i) ∧ Uses P.alphabet (τ i) ∧ expense (τ i) ≤ n) ∧
      (∀ {a} (i : Var Γ a), Preserves (frame P.rhs) a []
        ((frame P.rhs).denote (σ i)) ((frame P.rhs).denote (τ i))) := by
  induction Γ with
  | nil => refine ⟨empty,?_,?_⟩ <;> intro _ x <;> cases x
  | cons a Γ ih =>
    obtain ⟨τ,c,p⟩ := ih (fun b m => h b (List.mem_cons_of_mem _ m))
      (fun i => σ (.vs i)) (fun i => g (.vs i))
    obtain ⟨u,l,v,d,q⟩ := one (h a List.mem_cons_self) (g .vz).1 (g .vz).2
    refine ⟨push u τ,?_,?_⟩
    · intro t i
      cases i with
      | vz => exact ⟨l,v,d⟩
      | vs i => exact c i
    · intro t i
      cases i with
      | vz => exact q
      | vs i => exact p i

theorem via_suites (h : ∀ a ∈ P.unknowns, SuiteBound P a n) (s : Solvable P) :
    Affordable P n := by
  obtain ⟨m,yes⟩ := (eventually P).mp s
  obtain ⟨σ,e,g⟩ := search_iff.mp yes
  obtain ⟨τ,c,q⟩ := many h σ (fun i => ⟨(g i).1,(g i).2.1⟩)
  exact ⟨τ,Matching.Positive.replace e q,c⟩

theorem decision (bound : Problem → Nat)
    (h : ∀ P, ∀ a ∈ P.unknowns, SuiteBound P a (bound P)) (P : Problem) :
    search P (limit P (bound P)) = true ↔ Solvable P :=
  expense_decision bound (fun P => via_suites (h P)) P

end Matching.Positive
