import RouteHead

/-! At any available code, the constant rows distinguish all fixed
heads. If even one leaf is available, agreement on leaf tests
recovers the same head. -/
namespace Matching.Routes

open Rows CallDemand CallCode CallHead

variable {F : Frame} {K : Sig} {d n i m : Nat} {h : 2 ≤ d}
  {a b t : Ty} {q r : Query F a} {c : Code} {f g : F.Value a}
  {x y : Base F}

variable {k : Pick b a}

theorem Focus.one (p : Focus F K d a f k) (fit : 3 ≤ d) (u : Query F a) :
    At F K (by omega : 1 ≤ d) a (fun _ => u) f k :=
  p.2 _ fit _

theorem Focus.raw (p : Focus F K d a f k) (fit : 3 ≤ d) (u : Query F a) :
    ∃ z : Query F b, slot F b z = slot F a u ∧
      ground F b (get F k u) z = ground F a f u :=
  Path.answer (p.one fit u) (0 : Fin 1) (slot F a u)

theorem Focus.fixed (p : Focus F K d a f k) (fit : 3 ≤ d) {u : Query F a}
    (e : get F k u = constant F x b) : ground F a f u = x :=
  (p.one fit u).fixed (0 : Fin 1) e

theorem Focus.decode (p : Focus F K d a f k) (fit : 3 ≤ d)
    (v : Light F K h a.result n x y c) (m : Nat) :
    ask F a f (board F a.result n x y a m) = some c ↔ number k < m :=
  index v (p.one fit _) p.1 (j := (0 : Fin 1)) rfl

theorem Focus.signal (p : Focus F K d a f k) (fit : 3 ≤ d)
    (v : Light F K h a.result n x y c) :
    Jump F a n x y c f (number k) :=
  ⟨(p.decode fit v _).mpr (Nat.lt_succ_self _),
    fun g => Nat.lt_irrefl _ ((p.decode fit v _).mp g)⟩

theorem Focus.distinct (p : Focus F K d a f k) (fit : 3 ≤ d)
    (v : Light F K h a.result n x y c) :
    ¬ Determined F K h a f := by
  intro ok
  have t := p.signal fit v
  have hit := t.1
  exact t.2 (ok c (Group.in_pool hit) _ _ (v.ok _ _).1 (v.ok _ _).1
    ((v.ok _ _).2.trans (v.ok _ _).2.symm) (linked v.yes v.hit v.miss _ _ _) hit)

theorem Focus.unique (p : Focus F K d a f k) (fit : 3 ≤ d)
    (v : Light F K h a.result n x y c) {l : Pick t a} (r : Focus F K d a f l) :
    (⟨b,k⟩ : Σ b, Pick b a) = ⟨t,l⟩ := by
  have x := (p.decode fit v _).mp (r.signal fit v).1
  have y := (r.decode fit v _).mp (p.signal fit v).1
  exact Routes.unique _ _ (by omega)

theorem Focus.share (p : Focus F K d a f k) (fit : 3 ≤ d)
    (v : Light F K h a.result n x y c) (u : Inside F K h a g)
    (w : ∀ m, ask F a f (board F a.result n x y a m) = some c ↔
      ask F a g (board F a.result n x y a m) = some c) : Focus F K d a g k := by
  have signal := p.signal fit v
  have j : Jump F a n x y c g (number k) :=
    ⟨(w _).mp signal.1,fun z => signal.2 ((w _).mpr z)⟩
  obtain ⟨t,l,r,q⟩ := focus_jump fit u v j
  cases Routes.unique l k r
  exact q

theorem Focus.from_leaf (p : Focus F K d a f k) (fit : 3 ≤ d)
    (v : Light F K h a.result n x y c) (leaf : Group.Leaf c)
    (u : Inside F K h a g) (w : Group.SameLeaves F K h a f g) : Focus F K d a g k :=
  p.share fit v u (fun m => w _ (v.ok _ m).1 c leaf)

theorem Focus.projection {k : Pick (.atom i) a} (p : Focus F K d a f k)
    (fit : 3 ≤ d) (u : Query F a) : ground F a f u = get F k u :=
  p.fixed fit (x := get F k u) rfl

theorem Focus.functional (p : Focus F K d a f k) (fit : 3 ≤ d)
    (u : Focus F K d a g k) (s : ask F a f q ≠ ask F a g q) :
    2 ≤ b.order ∧ b.order < a.order := by
  refine ⟨?_,CallSource.smaller (in_domain k)⟩
  cases b with
  | arr z y =>
    have le : 1 ≤ z.order := by cases z <;> simp [Ty.order] <;> omega
    exact Nat.le_trans (Nat.succ_le_succ le) (Nat.le_max_left _ _)
  | atom i =>
    apply False.elim
    apply s
    rw [← at_slot,← at_slot,p.projection fit,u.projection fit]

end Matching.Routes
