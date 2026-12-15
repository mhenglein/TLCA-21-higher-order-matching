import RigidPath

/-! A decision procedure for arbitrary signatures. It uses the original
long-term search from the repository's fourth-order theorem. -/
namespace Matching.OnceSix.Rigid
open Ground
open Visibility (heads)
open OnceFive (count root)

def Single (P : Problem) :=
  (∃ T, P.unknowns = [T] ∧ T.order ≤ 6) ∧ count (nf P.lhs) = 1

def cap (P : Problem) := width P (heads (nf P.rhs))
def solve (P : Problem) := search P (limit P (cap P))

variable {T a : Ty}

/-- Supply a long witness over the input alphabet, which can contain
constants of any order, together with ground spares. -/
theorem initial_solution (lhs : Tm [T] a) (rhs : Tm [] a)
    (h : Solvable ⟨[T],a,lhs,rhs⟩) :
    ∃ x : Tm [] T, Long x ∧ Uses (symbols lhs ++ symbols rhs) x ∧
      Conv (sub (root x) lhs) rhs := by
  obtain ⟨n,hit⟩ := (eventually _).mp h
  obtain ⟨σ,e,g⟩ := search_iff.mp hit
  change Sub [T] [] at σ
  have p : @σ = @root T (σ .vz) := by
    funext _ i
    cases i with
    | vz => rfl
    | vs i => cases i
  have ok := g (.vz : Var [T] T)
  change Conv (sub σ lhs) rhs at e
  exact ⟨_,ok.1,ok.2.1,p ▸ e⟩

theorem bounded_solution (lhs : Tm [T] a) (rhs : Tm [] a)
    (o : T.order ≤ 6) (once : count (nf lhs) = 1)
    (h : Solvable ⟨[T],a,lhs,rhs⟩) :
    Affordable ⟨[T],a,lhs,rhs⟩ (cap ⟨[T],a,lhs,rhs⟩) := by
  let P : Problem := ⟨[T],a,lhs,rhs⟩
  have m : T ∈ P.palette := List.mem_flatMap.mpr
    ⟨T,List.mem_append_left _ List.mem_cons_self,T.mem_pieces⟩
  obtain ⟨x,l,u,e⟩ := initial_solution lhs rhs h
  have p : symbols lhs ⊆ P.alphabet := fun _ v => List.mem_append_left _ v
  obtain ⟨v,k,s,g⟩ := small_alphabet P.alphabet lhs
  rw [trim_fix p] at k
  rw [k.same_nf,(Tally.long_code v).1 s] at once
  have r := (follow (H := heads (nf rhs)) m o l u v g once (rootValid P T)
    (Nat.zero_lt_succ _)).1 s
  have eq := ((k.symm.subst (root x)).trans e).same_nf
  obtain ⟨y,b,v'⟩ := r (Nat.le_of_eq (congrArg heads eq))
  refine ⟨root y,(k.subst (root y)).trans (conv_iff.mpr (v'.trans eq)),?_⟩
  intro c i
  change Var [T] c at i
  cases i with
  | vz => exact b
  | vs i => cases i

/-- No input purity or maximum subterm order hypothesis. No restriction
on the type, order or symbols of proposed solutions. -/
theorem solve_iff (P : Problem) (h : Single P) : solve P = true ↔ Solvable P := by
  refine ⟨search_sound,fun s => search_iff.mpr (within ?_)⟩
  cases P with
  | mk Γ a lhs rhs =>
    obtain ⟨⟨T,e,o⟩,k⟩ := h
    change Γ = [T] at e
    subst Γ
    exact bounded_solution lhs rhs o k s

theorem open_iff (P : Problem) (h : Single P) :
    solve P = true ↔ OpenSolvable P := (solve_iff P h).trans (Matching.open_iff P).symm

theorem both_counts (lhs : Tm [T] a) (rhs : Tm [] a)
    (o : T.order ≤ 6) (_literal : count (code lhs) = 1) (once : count (nf lhs) = 1) :
    solve ⟨[T],a,lhs,rhs⟩ = true ↔ Solvable ⟨[T],a,lhs,rhs⟩ :=
  solve_iff _ ⟨⟨T,rfl,o⟩,once⟩

end Matching.OnceSix.Rigid
