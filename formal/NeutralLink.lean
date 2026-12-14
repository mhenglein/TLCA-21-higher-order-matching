import NeutralChoice
import StarTest

/-! Use the three-row relation to discharge mixed-world premises.
One counterexample shows why a condition just on each function's
unchanged arguments would be too weak. -/
namespace Matching.Neutral

open Rows CallDemand RootBit Fork

variable {F : Frame} {K : Sig} {d : Nat} {h : 2 ≤ d}
  {a : Ty} {G : Goal} {c : Code} {t : Test F K h G}

theorem swap {x y z : F.Value a} (p : Choice F c a x y z) : Choice F c a x z y := by
  induction a with
  | atom i =>
    intro n
    exact ⟨(p n).1.symm,fun u m l => ((p n).2 u m l).symm⟩
  | arr a b ia ib =>
    intro u v w e
    exact ib (p u w v (ia e))

def Nearby (t : Test F K h G) (i j : Fin t.w.n) :=
  ∀ {b x}, t.w.given b x → Choice F G.code b (x i) (x j) (x i)

theorem check_pair {l r : Fin 3 → Fin t.w.n}
    (p : ∀ {b x}, t.w.given b x → Choice F G.code b (x (l 0)) (x (l 1)) (x (l 2)))
    (q : ∀ {b x}, t.w.given b x → Choice F G.code b (x (r 0)) (x (r 1)) (x (r 2))) :
    Check t l r := by
  intro z v y w
  have u := choose_along (c := G.code) t.fit v (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)
  have a : Choice F G.code G.out (z 0) (z 1) (z 2) := by
    apply u
    rintro _ _ ⟨x,e,rfl|rfl⟩
    · exact p e
    · exact q e
  rcases ((choose_view F G.code G.out).1 _ _ _ a G.pos).1 with g|g
  · exact g.mpr y
  · exact g.mpr w

theorem by_seed (p : Nearby t t.neg t.seed)
    (q : ∀ j, t.keep j → Nearby t j t.seed ∧ Nearby t t.seed j) :
    NoFork t := by
  refine ⟨check_pair (fun e => p e) (fun e => swap (p e)),?_⟩
  intro j m
  obtain ⟨x,y⟩ := q j m
  exact ⟨check_pair (fun e => x e) (fun e => swap (y e)),
    check_pair (fun e => y e) (fun e => swap (x e))⟩

theorem shared (p : Nearby t t.neg t.seed)
    (q : ∀ j, t.keep j → Nearby t j t.seed ∧ Nearby t t.seed j)
    {v : Fin t.w.n → F.Value G.out} (r : Avail t G.out v)
    (ok : ∀ i, t.keep i → Hit F G (v i))
    (miss : ¬ Hit F G (v t.neg)) : Witness t :=
  loss (by_seed p q) r ok miss

theorem no_two {x y : F.Value a} {i n : Nat} {fit : 2+1 ≤ d}
    (e : Choice F c a x y x)
    {v : Star.Point 2 → F.Base i} (w : Star.Witness F K h fit a x y i n c v) :
    False := by
  have r : Choice F c (.atom i) (v 0) (v 1) (v 2) := by
    apply choose_along fit w.1 (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)
    intro b z g
    change Star.Given F K h 2 a x y b z at g
    cases g with
    | fixed s => exact choose_fixed fit s
    | @change j m l =>
      have alt : j = 1 ∨ j = 2 := by omega
      rcases alt with rfl|rfl
      · exact e
      · exact swap e
  rcases (r n).1 with y|y
  · exact w.2 1 (by decide) y
  · exact w.2 2 (by decide) y

theorem one_two :
    ¬ Choice Star.target Star.goalCode (Star.N 0)
      (Star.target.denote (Star.once 0)) (Star.target.denote (Star.twice 0))
      (Star.target.denote (Star.once 0)) := by
  intro p
  obtain ⟨v,w⟩ := Star.sample_sensitive (d := 3) (m := 2) (by decide) (by decide)
  exact no_two p w

end Matching.Neutral
