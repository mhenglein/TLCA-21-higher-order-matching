import MeetRestore

/-! At one short observation, arbitrary positive Church inputs can
impose only conjunctions of requirements that a coordinate equal one.
The statement concerns a single derivation over the product. -/
namespace Matching.Meet

open Rows CallDemand Star

variable {F : Frame} {K : Sig} {d i n : Nat} {h : 2 ≤ d}
  {D : CallCode.Closed} {f : F.Value (U i)} {x : F.Base i}

theorem keep_next (os : OneSlot D) (p : Inside F K h (U i) f)
    (u : Inside F K h (.atom i) x) {t : Code} (q : D.test i n t)
    (a : F.read x n = some t) (b : F.read (f x) n = some t) :
    F.read (f (f x)) n = some t := by
  have g : CallCode.Rel D F K h (.atom i) x (f x) := by
    refine ⟨u,inside_app p u,?_⟩
    intro m c w e
    have r := os _ _ _ _ _ q w
    subst m
    exact b.trans (a.symm.trans e)
  exact ((CallCode.self D p).2.2 _ _ g).2.2 _ _ q b

theorem later (os : OneSlot D) (S : Short D F K h i) (p : Inside F K h (U i) f)
    (u : Inside F K h (.atom i) x) {t : Code} (q : D.test i n t) (k : Nat) :
    F.read (iter F i f (k+2) x) n = some t ↔ F.read (f (f x)) n = some t := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    have r := iter_in p u k
    constructor
    · exact fun b => ih.mp (S p (inside_app p r) n t q b)
    · intro g
      have w := ih.mpr g
      exact keep_next os p (inside_app p r) q (S p r n t q w) w

theorem change_number (os : OneSlot D) (S : Short D F K h i) {k l : Nat}
    (m : k = 0 → l = 0) :
    CallCode.Rel D F K h (N i) (F.denote (numeral i (k+1))) (F.denote (numeral i (l+1))) := by
  apply CallCode.compare (num_in _ _ _ _ _) (num_in _ _ _ _ _)
  rintro ⟨f,x,n⟩ w t q e
  change D.test i n t at q
  change F.read (F.denote (numeral i (k+1)) f x) n = some t at e
  change F.read (F.denote (numeral i (l+1)) f x) n = some t
  erw [num_eval] at e ⊢
  cases l with
  | zero => exact fewer S w.1 w.2.1 q e
  | succ l =>
    cases k with
    | zero => cases m rfl
    | succ k => exact (later os S w.1 w.2.1 q l).mpr ((later os S w.1 w.2.1 q k).mp e)

variable {I A : Type} {w : World F.Base d} {row : (I → A) → Fin w.n}

/-- The digit zero stands for the numeral one. Other digits are
arbitrary positive numbers of additional iterations. The available
digits can vary with the coordinate. -/
def Axes (F : Frame) (K : Sig) (h : 2 ≤ d) (w : World F.Base d)
    (row : (I → A) → Fin w.n) (i : Nat) (digit : I → A → Nat) :=
  ∀ {b v}, w.given b v →
    (∃ u, Inside F K h b u ∧ ∀ t, v (row t) = u) ∨
    ∃ j, ∃ e : b = N i, ∀ t, e ▸ v (row t) = F.denote (numeral i (digit j (t j)+1))

theorem conjunction (fit : 3 ≤ d) (T : Table I) (os : OneSlot D)
    (S : Short D F K h i) (digit : I → A → Nat) (u : Axes F K h w row i digit)
    {a : Ty} {v : Fin w.n → F.Value a} {k : Bool} (r : Der K F.interp d w a v k)
    {q : Query F a} (z : Valid F K h a q) {c : Code} (t : D.test a.result (CallCode.slot F a q) c)
    {seed : I → A} (p : ask F a (v (row seed)) q = some c) :
    ∃ required : I → Prop, ∀ x,
      ask F a (v (row x)) q = some c ↔ ∀ j, required j → digit j (x j) = 0 := by
  let P := fun x => ask F a (v (row x)) q = some c
  have g : Reads D F K h w row := by
    intro b y e
    rcases u e with fixed|⟨j,rfl,s⟩
    · exact .inl fixed
    · refine .inr ⟨j,fun b => F.denote (numeral i (digit j b+1)),?_,s⟩
      exact fun _ _ => numbers os S _ _
  have b : Box P := box fit g r z t
  have down (x y : I → A) (l : ∀ j, digit j (x j) = 0 → digit j (y j) = 0) :
      P x → P y := by
    have m : CallCode.Rel D F K h a (v (row x)) (v (row y)) := by
      apply CallCode.along r
      intro b v e
      rcases u e with ⟨f,w,fq⟩|⟨j,rfl,s⟩
      · rw [fq,fq]
        exact CallCode.self _ w
      · change ∀ y, v (row y) = F.denote (numeral i (digit j (y j)+1)) at s
        rw [s,s]
        exact change_number os S (l j)
    exact CallCode.observations m z _ t
  refine ⟨fun j => ∀ x, P x → digit j (x j) = 0,?_⟩
  intro x
  refine ⟨fun h _ u => u x h,fun m => ?_⟩
  apply paste b T p
  intro j
  have source : ∃ y, P y ∧ (digit j (y j) = 0 → digit j (x j) = 0) := by
    by_cases sm : digit j (x j) = 0
    · exact ⟨seed,p,fun _ => sm⟩
    · apply Classical.byContradiction
      intro no
      exact sm (m j (fun y a => Classical.byContradiction
        (fun ne => no ⟨y,a,fun f => (ne f).elim⟩)))
  obtain ⟨y,u,k⟩ := source
  let z := fun i => if T.eq i j then x i else y i
  refine ⟨z,down y z ?_ u,ite_eq_left ((T.correct j j).mpr rfl)⟩
  · intro i
    unfold z
    split
    · next e =>
      have eq := (T.correct i j).mp e
      subst i
      exact k
    · exact id

end Matching.Meet
