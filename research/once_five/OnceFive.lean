import OncePath

/-! Single occurrence after normalization. The literals need not
already be long. Atoms count as one. -/
namespace Matching.OnceFive
open Ground
open Visibility (heads)
variable {Γ : Ctx} {a b T : Ty}

def root (x : Tm [] T) : Sub [T] [] := push x empty

theorem rootValid (T : Ty) : Valid (root (T := T)) := by
  intro a i
  cases i with
  | vz =>
    refine ⟨?_,fun h => False.elim (h rfl)⟩
    intro _
    have k : (fun x : Tm [] T => root x .vz) =
        (fun x : Tm [] (Interpolation.domains [] T) =>
          Interpolation.feed (Γ := []) (a := T) empty (sub empty x)) := by
      funext x
      change x = sub empty x
      rw [empty_unique empty vars,sub_id]
    rw [k]
    exact .tuple empty (by intro _ x; cases x)
  | vs i => cases i

def cutoff (P : Problem) := limit P (budget P (heads (nf P.rhs)))

def options (V : Ctx) (d : Nat) : (Γ : Ctx) → List (Sub Γ [])
  | [] => [empty]
  | a :: Γ => (raw V d [] a).flatMap fun t =>
      (options V d Γ).map fun σ => push t σ

def solve (P : Problem) : Bool :=
  (options P.palette (cutoff P) P.unknowns).any (fun σ => check (sub σ P.lhs) P.rhs)

theorem sound (P : Problem) (h : solve P = true) : Solvable P := by
  obtain ⟨σ,_,e⟩ := List.any_eq_true.mp h
  exact ⟨σ,check_iff.mp e⟩

theorem solution (lhs : Tm [T] a) (rhs : Tm [] a)
    (p : symbols lhs ⊆ []) (q : symbols rhs ⊆ [])
    (h : Solvable ⟨[T],a,lhs,rhs⟩) :
    ∃ x : Tm [] T, Long x ∧ Uses [] x ∧ Conv (sub (root x) lhs) rhs := by
  obtain ⟨σ,e⟩ := h
  change Sub [T] [] at σ
  change Conv (sub σ lhs) rhs at e
  have r := e.trimmed []
  rw [trim_sub,trim_fix p,trim_fix q] at r
  obtain ⟨x,b,l,g⟩ := small_alphabet [] (σ .vz)
  refine ⟨x,l,g,Conv.trans (sub_congr _ _ _ ?_) r⟩
  intro c i
  cases i with
  | vz => exact b.symm
  | vs i => cases i

theorem search_hit (lhs : Tm [T] a) (rhs : Tm [] a)
    (o : T.order ≤ 5) (once : count (nf lhs) = 1)
    (p : symbols lhs ⊆ []) (q : symbols rhs ⊆ [])
    (h : Solvable ⟨[T],a,lhs,rhs⟩) : solve ⟨[T],a,lhs,rhs⟩ = true := by
  let P : Problem := ⟨[T],a,lhs,rhs⟩
  have m : T ∈ P.palette := List.mem_flatMap.mpr
    ⟨T,List.mem_append_left _ List.mem_cons_self,T.mem_pieces⟩
  obtain ⟨x,l,u,e⟩ := solution lhs rhs p q h
  obtain ⟨v,k,s,g⟩ := small_alphabet [] lhs
  rw [trim_fix p] at k
  rw [k.same_nf,(Tally.long_code v).1 s] at once
  obtain ⟨j,le,z⟩ := stop P (budget P (heads (nf rhs)))
  have r := (follow z m o l u v g once (rootValid T) (Nat.zero_lt_succ _)).1 s
  have eq := ((k.symm.subst (root x)).trans e).same_nf
  obtain ⟨y,⟨t,w,f⟩,a'⟩ := r (Nat.le_of_eq (congrArg heads eq))
  have c : Solves P (root y) :=
    (k.subst (root y)).trans (conv_iff.mpr (a'.trans eq))
  have d : Solves P (root t) := by
    apply Ground.replace c
    intro b i
    change Var [T] b at i
    cases i with
    | vz => exact f
    | vs i => cases i
  refine List.any_eq_true.mpr ⟨root t,?_,check_iff.mpr d⟩
  exact List.mem_flatMap.mpr ⟨t,enumerated (grow w le),List.mem_map.mpr
    ⟨empty,List.mem_cons_self,rfl⟩⟩

def Single (P : Problem) :=
  (∃ T, P.unknowns = [T] ∧ T.order ≤ 5) ∧ count (nf P.lhs) = 1 ∧
    symbols P.lhs ⊆ [] ∧ symbols P.rhs ⊆ []

/-- Arbitrary types and constants in substitutions. Any number of input
atoms. No bound on the rest of the input or on the closed target. -/
theorem solve_iff (P : Problem) (h : Single P) : solve P = true ↔ Solvable P := by
  refine ⟨sound P,?_⟩
  cases P with
  | mk Γ a lhs rhs =>
    obtain ⟨⟨T,e,o⟩,k,p,q⟩ := h
    change Γ = [T] at e
    subst Γ
    exact search_hit lhs rhs o k p q

theorem open_iff (P : Problem) (h : Single P) :
    solve P = true ↔ OpenSolvable P := (solve_iff P h).trans (Matching.open_iff P).symm

/-- In particular one may impose the literal count and exact order. -/
theorem both_counts (lhs : Tm [T] a) (rhs : Tm [] a)
    (o : T.order = 5) (_literal : count (code lhs) = 1) (once : count (nf lhs) = 1)
    (p : symbols lhs ⊆ []) (q : symbols rhs ⊆ []) :
    solve ⟨[T],a,lhs,rhs⟩ = true ↔ Solvable ⟨[T],a,lhs,rhs⟩ :=
  solve_iff _ ⟨⟨T,rfl,Nat.le_of_eq o⟩,once,p,q⟩

end Matching.OnceFive
