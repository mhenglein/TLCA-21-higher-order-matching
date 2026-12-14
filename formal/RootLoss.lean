import RootContext

/-! Every failed replacement in a maximal tuple loses a reply which
an inside map can test using exactly the original target. -/
namespace Matching.RootBit

open Rows CallDemand LimitTest

variable {F : Frame} {K : Sig} {d : Nat} {h : 2 ≤ d}
  {P : Problem} {e : Tuple P} {a : Ty} {G : Goal}

def Loss (F : Frame) (K : Sig) (h : 2 ≤ d) (G : Goal) (a : Ty) (x y : F.Value a) :=
  ∃ q, Valid F K h a q ∧ ∃ c, Down F K h G (.atom a.result) (CallCode.slot F a q) c ∧
    ask F a x q = some c ∧ ask F a y q ≠ some c

theorem loss {x y : F.Value a} (u : Inside F K h a x) (v : Inside F K h a y)
    (p : ¬ Order F K h G a x y) : Loss F K h G a x y := by
  apply Classical.byContradiction
  intro no
  apply p
  apply compare u v
  intro q w c r z
  exact Classical.byContradiction fun miss => no ⟨q,w,c,r,z,miss⟩

theorem locked (p : Fixed P e) (i : Var P.unknowns a)
    {v : (frame P.rhs).Value a} (nv : Named (frame P.rhs) P.alphabet a v)
    (sv : Order (frame P.rhs) P.alphabet h (target P) a (e i) v) :
    Named (frame P.rhs) P.alphabet a (e i) := by
  obtain ⟨r,at_i,other⟩ := change (F := frame P.rhs) e i v
  have ok : ∀ {b} (j : Var P.unknowns b), r j = e j ∨
      Named (frame P.rhs) P.alphabet b (r j) := by
    intro b j
    rcases other j with eq | ⟨rfl,rfl⟩
    · exact .inl eq
    · exact .inr (at_i.symm ▸ nv)
  have ur : Universal P r := by
    apply (universal_iff r).mpr
    intro k hk b j
    rcases ok j with eq | n
    · exact (congrArg (Pass P.alphabet (frame P.rhs).interp hk b) eq.symm).mp
        ((universal_iff e).mp p.1.2 k hk j)
    · exact passes_named n hk
  have rr : Reads P r := by
    apply read (h := h) p.1.1
    intro b j
    rcases other j with eq | ⟨rfl,rfl⟩
    · rw [eq]; exact same _ (inside_of_universal p.1.2 h j)
    · rw [at_i]; exact sv
  apply p.2 r ⟨rr,ur⟩ _ i (at_i.symm ▸ nv)
  intro b j old
  exact (ok j).elim (fun z => z.symm ▸ old) id

theorem obstruction (bad : ¬ Suffices P) :
    ∃ e : Tuple P, Fixed P e ∧ ∃ a, ∃ i : Var P.unknowns a,
      ¬ Named (frame P.rhs) P.alphabet a (e i) ∧
      ∀ d, ∀ h : 2 ≤ d, ∀ t : Tm [] a, Uses P.alphabet t →
        Loss (frame P.rhs) P.alphabet h (target P) a (e i) ((frame P.rhs).denote t) := by
  obtain ⟨r,p,⟨a,i,n⟩,_⟩ := CallDemand.obstruction bad
  refine ⟨@r,p,a,i,n,?_⟩
  intro k hk t u
  exact loss (inside_of_universal p.1.2 hk i) (Ceiling.denoted u)
    (fun s => n (locked p i ⟨t,u,rfl⟩ s))

end Matching.RootBit
