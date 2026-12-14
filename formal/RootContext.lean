import RootOrder

/-! Three forms of positive comparison for one fixed readback:
by continuations, by the logical order and by individual valid calls. -/
namespace Matching.RootBit

open Rows CallDemand CallCode

variable {F : Frame} {K : Sig} {d : Nat} {h : 2 ≤ d}
  {a : Ty} {G : Goal} {x y : F.Value a}

def Contextual (F : Frame) (K : Sig) (h : 2 ≤ d) (G : Goal)
    (a : Ty) (x y : F.Value a) :=
  ∀ H : F.Value (a ⇒ G.out), Inside F K h (a ⇒ G.out) H → Hit F G (H x) → Hit F G (H y)

def Selected (F : Frame) (K : Sig) (h : 2 ≤ d) (G : Goal)
    (a : Ty) (x y : F.Value a) :=
  ∀ q, Valid F K h a q → ∀ c, Down F K h G (.atom a.result) (slot F a q) c →
    ask F a x q = some c → ask F a y q = some c

theorem preserve (p : Order F K h G a x y) : Contextual F K h G a x y := by
  intro H w
  have t := (same G w).2.2 _ _ p
  exact (both F K h G G.out).1 _ _ t _ _ (root F K h G)

theorem query {q : Query F a} (u : Valid F K h a q)
    {H : F.Value (.atom a.result ⇒ G.out)} (p : Inside F K h (.atom a.result ⇒ G.out) H) :
    Inside F K h (a ⇒ G.out) (fun v => H (CallHead.ground F a v q)) := by
  induction a with
  | atom => exact p
  | arr _ _ _ ih => exact fix_right (ih u.2 p) u.1

theorem calls (p : Contextual F K h G a x y) : Selected F K h G a x y := by
  rintro q v c ⟨_,H,w,e⟩
  rw [← CallHead.at_slot,← CallHead.at_slot]
  exact fun z => (e _).mp (p _ (query (G := G) v w) ((e _).mpr z))

theorem compare (u : Inside F K h a x) (v : Inside F K h a y)
    (p : Selected F K h G a x y) : Order F K h G a x y := by
  induction a with
  | atom i =>
    refine ⟨u,v,?_⟩
    intro n c q e
    by_cases l : n < F.limit
    · exact p n l c q e
    · change F.read x n = some c at e
      simp [Frame.read,l] at e
  | arr _ _ _ ih =>
    refine ⟨u,v,?_⟩
    intro f g z
    have vf := (sides z).1
    exact chain (ih (inside_app u vf) (inside_app v vf) (fun q w => p (f,q) ⟨vf,w⟩))
      ((same G v).2.2 f g z)

theorem exact_test (u : Inside F K h a x) (v : Inside F K h a y) :
    Contextual F K h G a x y ↔ Selected F K h G a x y :=
  ⟨calls,fun p => preserve (compare u v p)⟩

theorem term {Γ : Ctx} {s r : Assignment F.Base Γ} (t : Tm Γ a) (u : Uses K t)
    (p : ∀ {b} (j : Var Γ b), Order F K h G b (s j) (r j)) :
    Order F K h G a (eval F.interp s t) (eval F.interp r t) := by
  let w : World F.Base d := ⟨2,h,fun b x => Order F K h G b (x 0) (x 1)⟩
  let e : Fin w.n → Assignment F.Base Γ := fun i {_} x => if i = (0 : Fin 2) then s x else r x
  have z : Der K F.interp d w a (fun i => eval F.interp (e i) t) true := by
    apply evaluate t u e
    intro b j
    exact (reflect_reify K F.interp d b).2 w _
      ((reflect_reify K F.interp d b).1 w _ (.var (p j)))
  exact transport z (0 : Fin 2) (1 : Fin 2) (fun q => q)

theorem read {P : Problem} {e g : Tuple P} (r : Reads P e)
    (s : ∀ {b} (i : Var P.unknowns b),
      Order (frame P.rhs) P.alphabet h (target P) b (e i) (g i)) : Reads P g := by
  have u : Uses P.alphabet P.lhs := allowed_term (fun _ p => List.mem_append_left _ p)
  have v := term P.lhs u s
  exact (both _ _ _ _ P.result).1 _ _ v 0 _ (root _ _ h (target P)) r

end Matching.RootBit
