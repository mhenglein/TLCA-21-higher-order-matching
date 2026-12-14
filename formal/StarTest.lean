import StarUnary

/-! One atom, one unary symbol, one observable rigid leaf. -/
namespace Matching.Star

open Rows CallDemand

def sample : Problem := ⟨[N 0], .atom 0,
  .app (.app (.var .vz) (.con 2)) (.con 1),
  .app (.con 2) (.con 1 : Tm [] (.atom 0))⟩

abbrev target := frame sample.rhs
abbrev symbolsUsed := sample.alphabet
abbrev seed := target.denote (.con 2 : Tm [] (U 0))
abbrev arg := target.denote (.con 1 : Tm [] (.atom 0))
abbrev goalCode := Code.app (.atom 0) (.con 2) (.con 1)

variable {d m : Nat}

theorem inputs (h : 2 ≤ d) :
    Inside target symbolsUsed h (U 0) seed ∧ Inside target symbolsUsed h (.atom 0) arg := by
  constructor <;> apply Ceiling.denoted <;> simp [Uses,Allowed,symbolsUsed,Problem.alphabet,sample,symbols]

theorem sample_identity (h : 2 ≤ d) (size : (queries target (U 0)).length ≤ d)
    (H : target.Value (N 0 ⇒ U 0)) (p : Inside target symbolsUsed h (N 0 ⇒ U 0) H) :
    PreservesInput target symbolsUsed h 0 (H (target.denote (once 0))) ↔
    PreservesInput target symbolsUsed h 0 (H (target.denote (twice 0))) :=
  no_separator size p (inputs h).2 (n := 0) (r := 1) rfl

theorem sample_sensitive (h : 2 ≤ d) (fit : m+1 ≤ d) :
    ∃ w, Witness target symbolsUsed h fit (N 0)
      (target.denote (once 0)) (target.denote (twice 0)) 0 0 goalCode w := by
  let H := target.denote (.lam (.var .vz) : Tm [] (N 0 ⇒ N 0))
  have p : Inside target symbolsUsed h (N 0 ⇒ U 0 ⇒ U 0) H :=
    Ceiling.denoted (by trivial)
  have u : Valid target symbolsUsed h (U 0) (arg,(0 : Nat)) :=
    ⟨(inputs h).2,show 0 < target.limit from Nat.zero_lt_succ _⟩
  have yes : ask target (U 0) seed (arg,(0 : Nat)) = some goalCode := rfl
  have no : ask target (U 0) (target.denote (twice 0) seed) (arg,(0 : Nat)) = none := rfl
  exact repeated (fit := fit) (x := target.denote (once 0)) (y := target.denote (twice 0))
    (v := target.denote (twice 0) seed) (c := goalCode) p (inputs h).1 rfl rfl rfl u
      (fun eq => by have z := eq.mp yes; rw [no] at z; cases z)

end Matching.Star
