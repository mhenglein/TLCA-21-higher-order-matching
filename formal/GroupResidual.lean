import GroupSolve

/-! A missed negative has a fixed gap at a nonleaf, against a term
agreeing on every leaf at every comparison budget at least three. -/
namespace Matching.Group

open Rows CallDemand

variable {P : Problem} {a : Ty} {F : Frame} {K : Sig}
  {v w : F.Value a} {d : Nat}

theorem onward (h : 2 ≤ d) (l : 3 ≤ d)
    (g : SameLeaves F K (d := 3) (by decide) a v w) : SameLeaves F K h a v w :=
  fun q b => g q (RootBit.valid_down l b)

theorem residual (bad : ¬ LimitTest.Suffices P) :
    ∃ e : Tuple P, Fixed P e ∧ ∃ a, ∃ j : Var P.unknowns a,
      ¬ Named (frame P.rhs) P.alphabet a (e j) ∧ ∃ t : Tm [] a, Uses P.alphabet t ∧
        let F := frame P.rhs
        let G := RootBit.target P
        let y := F.denote t
        (∀ d, ∀ h : 2 ≤ d, 3 ≤ d → SameLeaves F P.alphabet h a (e j) y) ∧
        ∃ q : Query F a, ∃ c, ∃ H : F.Value (.atom a.result ⇒ G.out),
          ¬ Leaf c ∧
          (∀ d, ∀ h : 2 ≤ d, Valid F P.alphabet h a q ∧ Inside F P.alphabet h (.atom a.result ⇒ G.out) H) ∧
          RootBit.Occurs G (.atom a.result) (CallCode.slot F a q) c ∧
          (∀ z, RootBit.Hit F G (H z) ↔ F.read z (CallCode.slot F a q) = some c) ∧
          ask F a (e j) q = some c ∧ ask F a y q ≠ some c := by
  obtain ⟨e,r,a,j,n,g⟩ := RootBit.fixed_obstruction bad
  obtain ⟨σ,u,x⟩ := simultaneous ((LimitTest.universal_iff e).mp r.1.2 _ (one P))
  obtain ⟨q,c,H,w,m,z,s,b⟩ := g (σ j) (u j)
  exact ⟨e,r,a,j,n,σ j,u j,fun _ h l => onward h l (x j),q,c,H,
    fun leaf => b ((x j q (w 3 (by decide)).1 c leaf).mp s),w,m,z,s,b⟩

end Matching.Group
