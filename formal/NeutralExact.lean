import NeutralLink

/-! The common loss in a compatible triple cannot come from a
proper part of the original test. -/
namespace Matching.Neutral

open Rows CallDemand RootBit Fork

variable {F : Frame} {K : Sig} {d : Nat} {h : 2 ≤ d}
  {a : Ty} {G : Goal} {c : Code} {t : Test F K h G}

theorem query (fit : 3 ≤ d) {x y z : F.Value a} (p : Choice F c a x y z)
    {q : Query F a} (u : Valid F K h a q) :
    Row c (ask F a x q) (ask F a y q) (ask F a z q) := by
  induction a with
  | atom i => exact p q
  | arr a b _ ih => exact ih (p _ _ _ (choose_fixed fit u.1)) u.2

theorem same_test (p : Nearby t t.neg t.seed)
    (q : ∀ j, t.keep j → Nearby t j t.seed ∧ Nearby t t.seed j)
    {v : Fin t.w.n → F.Value G.out} (r : Avail t G.out v)
    (ok : ∀ i, t.keep i → Hit F G (v i)) (miss : ¬ Hit F G (v t.neg)) :
    ∃ a x, t.w.given a x ∧ a.result = G.out.result ∧
      ∃ u, Valid F K h a u ∧ CallCode.slot F a u = G.pos ∧
        (∀ i, t.keep i → ask F a (x i) u = some G.code) ∧
        ask F a (x t.neg) u ≠ some G.code := by
  obtain ⟨a,x,m,u,w,z,e,g,b⟩ := shared p q r ok miss
  obtain ⟨k,j⟩ := CallCode.path e.1
  rcases j with ⟨l,n,o⟩|s
  · cases o
    exact ⟨a,x,m,l,u,w,n,g,b⟩
  · have j := query t.fit (p m) w
    exact (b ((j.2 z k s).1.mpr (g _ t.mem))).elim

end Matching.Neutral
