import RootPower

/-! Choose the same output test at every budget. For a fixed failed
replacement also choose its query, code and inside tester once for all
budgets, without computing when the passing sets stabilize. -/
namespace Matching.RootBit

open Rows CallDemand Star

variable {F : Frame} {K : Sig} {G : Goal} {a : Ty} {d k : Nat}
  {h : 2 ≤ d} {hk : 2 ≤ k}

theorem uniform (K : Sig) {x : F.Value G.out} (hit : Hit F G x) :
    ∃ c, let q := start F G.out G.pos
         let n := CallCode.slot F G.out q
         (∀ y, Hit F G y ↔ ask F G.out y q = some c) ∧
         ∀ d, ∀ h : 2 ≤ d, Valid F K h G.out q ∧
           Down F K h G (.atom G.out.result) n c ∧
           ∀ {a m s} (T : Grid m s d) (X : Fin s → F.Value a),
             (Changes F K h G a T X ↔ Full F K h a T X G.out.result n c) := by
  obtain ⟨c,_,e⟩ := opening (root F K (Nat.le_refl 2) G) hit
  refine ⟨c,e,?_⟩
  intro d h
  obtain ⟨z,sel,r⟩ := opening (root F K h G) hit
  have eq : z = c := Option.some.inj (((r x).mp hit).symm.trans ((e x).mp hit))
  subst z
  have u := (initial K h hit).1
  exact ⟨u,sel,fun _ _ => ⟨from_goal u e,to_goal sel⟩⟩

theorem valid_down {q : Query F a} (le : d ≤ k) (v : Valid F K hk a q) :
    Valid F K h a q := by
  induction a with
  | atom => exact v
  | arr _ _ _ ih => exact ⟨inside_decrease le v.1, ih v.2⟩

def Steady (F : Frame) (K : Sig) (G : Goal) (a : Ty) (x y : F.Value a) :=
  ∃ q : Query F a, ∃ c, ∃ H : F.Value (.atom a.result ⇒ G.out),
    (∀ d, ∀ h : 2 ≤ d, Valid F K h a q ∧ Inside F K h (.atom a.result ⇒ G.out) H) ∧
    Occurs G (.atom a.result) (CallCode.slot F a q) c ∧
    (∀ z, Hit F G (H z) ↔ F.read z (CallCode.slot F a q) = some c) ∧
    ask F a x q = some c ∧ ask F a y q ≠ some c

theorem steady_loss {x y : F.Value a}
    (p : ∀ d, ∀ h : 2 ≤ d, Loss F K h G a x y) : Steady F K G a x y := by
  let b := Ty.arr (.atom a.result) G.out
  let L := (queries F a).flatMap fun q => (F.table b).rows.map fun H => (q,H)
  let R := fun d (t : Query F a × F.Value b) =>
    (∀ h : 2 ≤ d, Valid F K h a t.1 ∧ Inside F K h b t.2) ∧
    ∃ c, Occurs G (.atom a.result) (CallCode.slot F a t.1) c ∧
      (∀ z, Hit F G (t.2 z) ↔ F.read z (CallCode.slot F a t.1) = some c) ∧
      ask F a x t.1 = some c ∧ ask F a y t.1 ≠ some c
  have dec : ∀ d k, d ≤ k → ∀ t, R k t → R d t := by
    intro d k le t u
    refine ⟨fun h => ?_,u.2⟩
    obtain ⟨v,w⟩ := u.1 (Nat.le_trans h le)
    exact ⟨valid_down le v,inside_decrease le w⟩
  have each : ∀ d, ∃ t ∈ L, R d t := by
    intro d
    have hd : 2 ≤ d+2 := by omega
    obtain ⟨q,v,c,⟨path,H,u,e⟩,w,z⟩ := p (d+2) hd
    refine ⟨(q,H),List.mem_flatMap.mpr ⟨q,listed v,List.mem_map.mpr
      ⟨H,(F.table b).covers H,rfl⟩⟩,dec d (d+2) (by omega) _ ?_⟩
    exact ⟨fun _ => ⟨v,u⟩,c,path,e,w,z⟩
  obtain ⟨⟨q,H⟩,_,r⟩ := LimitTest.fixed L R dec each
  obtain ⟨c,ok⟩ := (r 2).2
  exact ⟨q,c,H,fun d => (r d).1,ok⟩

theorem fixed_obstruction {P : Problem} (bad : ¬ LimitTest.Suffices P) :
    ∃ e : Tuple P, Fixed P e ∧ ∃ a, ∃ i : Var P.unknowns a,
      ¬ Named (frame P.rhs) P.alphabet a (e i) ∧
      ∀ t : Tm [] a, Uses P.alphabet t →
        Steady (frame P.rhs) P.alphabet (target P) a (e i) ((frame P.rhs).denote t) := by
  obtain ⟨e,v,a,i,n,p⟩ := obstruction bad
  exact ⟨@e,v,a,i,n,fun t u => steady_loss fun d h => p d h t u⟩

end Matching.RootBit
