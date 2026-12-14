import RootStable

/-! Nested selected tests compose. At a ground goal a failure to
preserve a success either appears at an argument unchanged or is
visible through a properly smaller selected test on an argument. -/
namespace Matching.RootBit

open Rows CallDemand CallCode

variable {F : Frame} {K : Sig} {G : Goal} {a b : Ty} {d i n : Nat}
  {h : 2 ≤ d} {c : Code} {q r : Query F a}

def groundGoal (i n : Nat) (c : Code) : Goal := ⟨.atom i,n,c⟩

theorem descend {j l : Nat} {z : Code}
    (p : Reach G.out.result G.pos G.code i n c) (u : Reach i n c j l z) :
    Reach G.out.result G.pos G.code j l z := by
  induction u with
  | here => exact p
  | body _ ih => exact .body ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem nest {j : Nat} {z : Code}
    (p : Down F K h G b n c) (u : Down F K h ⟨b,n,c⟩ a j z) :
    Down F K h G a j z := by
  obtain ⟨r,H,w,e⟩ := p
  obtain ⟨t,I,v,s⟩ := u
  exact ⟨descend (G := G) r t,_,fix_left w v,fun x => (e _).trans (s x)⟩

theorem local_call {x y : F.Value a} (p : Order F K h G a x y)
    (u : Valid F K h a q) (v : Valid F K h a r)
    (z : slot F a q = slot F a r)
    (g : ∀ {b x y}, Pair F a q r b x y → Selected F K h G b x y)
    (t : Down F K h G (.atom a.result) (slot F a q) c)
    (hit : ask F a x q = some c) : ask F a y r = some c := by
  induction a with
  | atom =>
    change q = r at z
    subst r
    exact p.2.2 _ _ t hit
  | arr _ _ _ ih =>
    have m := compare u.1 v.1 (g .first)
    exact ih (p.2.2 _ _ m) u.2 v.2 z (fun e => g (.next e)) t hit

def Smaller (F : Frame) (K : Sig) (h : 2 ≤ d) (c : Code) (a : Ty)
    (q r : Query F a) :=
  ∀ {b x y}, Pair F a q r b x y → ∀ u, Valid F K h b u → ∀ z,
    Down F K h (groundGoal a.result (slot F a q) c) (.atom b.result) (slot F b u) z →
    z.parts.length < c.parts.length → ask F b x u = some z → ask F b y u = some z

theorem transmit {f : F.Value a} (t : Inside F K h a f)
    (u : Valid F K h a q) (w : Valid F K h a r) (z : slot F a q = slot F a r)
    (g : Smaller F K h c a q r) (hit : ask F a f q = some c) (miss : ask F a f r ≠ some c) :
    Lost F K h c a q r := by
  apply Classical.byContradiction
  intro no
  apply miss
  let goal := groundGoal a.result (slot F a q) c
  refine local_call (same goal t) u w z ?_ (root F K h goal) hit
  intro b x y e s vs l hl good
  rcases (path hl.1).2 with ⟨atom,sl,rfl⟩ | lt
  · have v := valid_inputs u w e
    exact Classical.byContradiction fun bad =>
      no ⟨_,domain e,atom,x,y,e,v.1,v.2,s,vs,sl,good,bad⟩
  · exact g e _ vs l hl lt good

end Matching.RootBit
