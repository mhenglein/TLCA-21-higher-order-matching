import RootLoss

/-! Full products with one fixed output test, even at arrow targets. -/
namespace Matching.RootBit

open Rows CallDemand Star

variable {F : Frame} {K : Sig} {d i n m s : Nat} {h : 2 ≤ d}
  {a b : Ty} {G : Goal} {c : Code} {X : Fin s → F.Value a} {T : Grid m s d}

theorem opening {x : F.Value b}
    (sel : Down F K h G b n c) (hit : (F.view b).down x n = some c) :
    ∃ z, Down F K h G (.atom b.result) (CallCode.slot F b (start F b n)) z ∧
      ∀ y, (F.view b).down y n = some c ↔ ask F b y (start F b n) = some z := by
  induction b generalizing n c with
  | atom => exact ⟨c,sel,fun _ => Iff.rfl⟩
  | arr a b _ ih =>
    let w := (F.view a).up (fun _ => some (.var n))
    change ((F.view b).down (x w) (n+1)).map Code.lam = some c at hit
    obtain ⟨u,e,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨z,t,v⟩ := ih (body sel) e
    refine ⟨z,t,?_⟩
    intro y
    change ((F.view b).down (y w) (n+1)).map Code.lam = some (.lam u) ↔
      ask F b (y w) (start F b (n+1)) = some z
    rw [← v]
    cases (F.view b).down (y w) (n+1) <;> simp

theorem one_bit (K : Sig) (h : 2 ≤ d) {x : F.Value G.out} (hit : Hit F G x) :
    ∃ q : Query F G.out, Valid F K h G.out q ∧
      ∃ c, Down F K h G (.atom G.out.result) (CallCode.slot F G.out q) c ∧
      ∀ y, Hit F G y ↔ ask F G.out y q = some c :=
  ⟨start F G.out G.pos,(initial K h hit).1,opening (root F K h G) hit⟩

def Changes (F : Frame) (K : Sig) (h : 2 ≤ d) (G : Goal)
    (a : Ty) (T : Grid m s d) (X : Fin s → F.Value a) :=
  ∃ x y, X x ≠ X y ∧ ∃ v : Fin T.rows → F.Value G.out,
    Der K F.interp d (power F K h a T X) G.out v true ∧
    ∀ j : Point m, 0 < j.val →
      ¬ (Hit F G (v (row T x y 0)) ↔ Hit F G (v (row T x y j)))

theorem fixed {z : F.Value b} (q : Inside F K h b z) :
    Der K F.interp d (power F K h a T X) b (fun _ => z) true :=
  (reflect_reify K F.interp d b).2 _ _
    ((reflect_reify K F.interp d b).1 _ _ (.var (.fixed q)))

theorem to_goal (sel : Down F K h G (.atom i) n c) (p : Full F K h a T X i n c) :
    Changes F K h G a T X := by
  obtain ⟨_,H,u,e⟩ := sel
  obtain ⟨x,y,ne,v,r,z⟩ := p
  refine ⟨x,y,ne,_,application (fixed u) r,?_⟩
  intro j hj eq
  exact z j hj ((e _).symm.trans (eq.trans (e _)))

theorem at_call {v : Fin T.rows → F.Value b}
    (p : Der K F.interp d (power F K h a T X) b v true)
    {q : Query F b} (u : Valid F K h b q) :
    Der K F.interp d (power F K h a T X) (.atom b.result)
      (fun j => CallHead.ground F b (v j) q) true := by
  induction b with
  | atom => exact p
  | arr b t _ ih => exact ih (application p (fixed u.1)) u.2

theorem from_goal {q : Query F G.out} (u : Valid F K h G.out q)
    (e : ∀ y, Hit F G y ↔ ask F G.out y q = some c)
    (p : Changes F K h G a T X) :
    Full F K h a T X G.out.result (CallCode.slot F G.out q) c := by
  obtain ⟨x,y,ne,v,r,z⟩ := p
  refine ⟨x,y,ne,_,at_call r u,?_⟩
  intro j hj
  rw [CallHead.at_slot,CallHead.at_slot]
  exact fun eq => z j hj ((e _).trans (eq.trans (e _).symm))

theorem reduction {x : F.Value G.out} (hit : Hit F G x) :
    ∃ n c, Down F K h G (.atom G.out.result) n c ∧
      ∀ {a m s} (T : Grid m s d) (X : Fin s → F.Value a),
      (Changes F K h G a T X ↔ Full F K h a T X G.out.result n c) := by
  obtain ⟨q,u,z,t,e⟩ := one_bit K h hit
  exact ⟨_,z,t,fun _ _ => ⟨from_goal u e,to_goal t⟩⟩

theorem instance_test (P : Problem) (h : 2 ≤ d) :
    let F := frame P.rhs
    ∃ n c, Down F P.alphabet h (target P) (.atom P.result.result) n c ∧
      ∀ {a m s} (T : Grid m s d) (X : Fin s → F.Value a),
      (Changes F P.alphabet h (target P) a T X ↔ Full F P.alphabet h a T X P.result.result n c) := by
  have p : Hit (frame P.rhs) (target P) ((frame P.rhs).denote P.rhs) :=
    ((frame P.rhs).accurate_nf P.rhs).2 ⟨fun _ e => e,Nat.lt_succ_self _⟩
  exact reduction p

end Matching.RootBit
