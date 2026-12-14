import VisitTwins

namespace Matching.Visit

open Examples
open Twin (J K two)

/-- Two branches, each passing under pairs of function binders.
Only the selected child uses those local names. -/
def chain {Γ : Ctx} (y : Var Γ J) (x : Var Γ A) : Nat → Tm Γ A
  | 0 => .var x
  | n+1 => .app (.app (.var y) (.lam (.lam (.var (two x))))) (.lam (.lam
    (.app (.var .vz) (chain (two y) (two x) n))))

def forked (c : Var Γ Counting.Binary) (y : Var Γ J) (x : Var Γ A) (m n : Nat) : Tm Γ A :=
  .app (.app (.var c) (chain y x m)) (chain y x n)

variable {Γ Δ : Ctx} {B : Sig}

theorem branches (ρ : Ren Γ Δ) (y : Var Γ J) (x : Var Γ A) (n : Nat) :
    Long (chain (ρ y) (ρ x) n) ∧ Uses B (chain (ρ y) (ρ x) n) ∧
    ∃ ss, ss.length = n ∧ Along B Γ ρ (chain (ρ y) (ρ x) n) ss := by
  induction n generalizing Δ with
  | zero => exact ⟨.base (.var _),trivial,[],rfl,.stop _ _⟩
  | succ n ih =>
    obtain ⟨l,g,ss,p,h⟩ := ih (Δ := Counting.D :: Counting.D :: Δ) (fun j => two (ρ j))
    have e : Long (chain (ρ y) (ρ x) (n+1)) :=
      .base (.app (.app (.var _) (.lam (.lam (.base (.var _)))))
        (.lam (.lam (.base (.app (.var _) l)))))
    have u : Uses B (chain (ρ y) (ρ x) (n+1)) := ⟨⟨trivial,trivial⟩,trivial,g⟩
    let w : Tm Δ K :=
      .lam (.lam (.app (.var .vz) (chain (two (ρ y)) (two (ρ x)) n)))
    let f : Tm Γ (K ⇒ A) := .app (.var y) (.lam (.lam (.var (two x))))
    refine ⟨e,u,_,?_,Visit.step (b := A) (k := 2) (x := w) (g := f) (s := .stop) e u
      (.lam (.lam (.right h)))⟩
    exact congrArg Nat.succ p

theorem fork {c : Var Γ Counting.Binary} {y : Var Γ J} {x : Var Γ A}
    {m n : Nat} {ps : List (TraceCut.Trial Γ)}
    (p : Minimum B ps (forked c y x m n)) :
    m + n + ps.length ≤ 2 * cost ps (forked c y x m n) := by
  obtain ⟨l,g,ss,h,z⟩ := branches (B := B) sameΓ y x m
  obtain ⟨r,f,us,j,v⟩ := branches (B := B) sameΓ y x n
  have k := p.tree (.base (.app (.app (.var _) l) r)) ⟨⟨trivial,g⟩,f⟩
    (.split (.right z) v)
  rwa [List.length_append,h,j] at k

end Matching.Visit
