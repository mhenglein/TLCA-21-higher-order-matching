import CallRecover

/-! A finite-budget derivation cannot make another call forever.
At each higher input the sample hypothesis is used only to let all
its successful argument tests fit under the same induction. -/
namespace Matching.CallSource

open Rows CallDemand

variable {P : Problem} {F : Frame} {K : Sig} {Γ : Ctx} {a b A : Ty} {d n k M : Nat}
  {h : 2 ≤ d} {hk : n ≤ k} {e : Env F n Γ}

theorem fit_extend (r : Fit P F h A e) (t : a ∈ P.palette) {x : Fin n → F.Value a}
    (m : ∀ i, Inside F P.alphabet h a (x i))
    (g : Active A a ∨ ∃ l : Fin n → Frame.PartialCode, ∀ i, x i = (F.view a).up (l i)) :
    Fit P F h A (fun i => extend (x i) (e i)) := by
  refine ⟨List.cons_subset.mpr ⟨t,r.1⟩,fun i => model_extend (r.2.1 i) (m i),?_⟩
  intro _ j
  cases j with
  | vz => exact g
  | vs l => exact r.2.2 l

theorem answer_lam {f : Fin n → F.Value (a ⇒ b)}
    (r : ∀ x : Fin n → F.Value a, (∀ i, Inside F K h a (x i)) →
      (Active A a ∨ ∃ l : Fin n → Frame.PartialCode, ∀ i, x i = (F.view a).up (l i)) →
      Answer F K h A (fun i => extend (x i) (e i)) b (fun i => f i (x i))) :
    Answer F K h A e (a ⇒ b) f := by
  constructor
  · intro p c z
    have body (i : Fin n) : ∃ w,
        (F.view b).down (f i (fresh F a p i)) (p i + 1) = some w ∧ Code.lam w = c i :=
      Option.map_eq_some_iff.mp (z i)
    let w := fun i => Classical.choose (body i)
    obtain ⟨t,u,g⟩ := (r (fresh F a p) (fun i => probe _ _ _ _ _)
      (.inr ⟨fun i _ => some (.var (p i)),fun _ => rfl⟩)).1
      (fun i => p i + 1) w (fun i => (Classical.choose_spec (body i)).1)
    refine ⟨.lam t,u,?_⟩
    intro i
    exact (congrArg (Option.map Code.lam) (g i)).trans
      (congrArg some (Classical.choose_spec (body i)).2)
  · intro y q c z
    obtain ⟨t,u,g⟩ := (r (fun i => (q i).1) (fun i => (z i).1.1) (.inl (y .first))).2
      (fun j => y (.later j)) (fun i => (q i).2) c (fun i => ⟨(z i).1.2,(z i).2⟩)
    exact ⟨.lam t,u,g⟩

theorem recover (le : M ≤ k) (s : Sample P F h A M k) {w : World F.Base k}
    {v : Fin w.n → F.Value a} {q : Bool}
    (z : Der P.alphabet F.interp k w a v q)
    (m : n ≤ M) (r : Fin n → Fin w.n) (f : Fit P F h A e)
    (g : Maps w (grid F hk e) r) (y : (if q then a else Ty.atom a.result) ∈ P.palette) :
    a ∈ P.palette ∧ (if q then Answer F P.alphabet h A e else Neutral F P.alphabet h A e)
      a (fun i => v (r i)) := by
  induction z generalizing n Γ with
  | @var w a v x =>
    obtain ⟨j,eq⟩ := g x
    refine ⟨f.1 j.mem,?_⟩
    change Neutral _ _ _ _ _ _ _
    rw [show (fun i => v (r i)) = _ from eq]
    rcases f.2.2 j with u | ⟨l,p⟩
    · exact .inl ⟨fun h => ⟨_,u,h⟩, .var j,trivial,fun i => reflexive (f.2.1 i j)⟩
    · exact .inr ⟨l,p,fun _ _ h => ⟨.var j,trivial,l,p,h⟩⟩
  | @con _ a i u =>
    exact ⟨palette_symbol (P := P) u y,Or.inr ⟨fun _ _ => some (.con i),fun _ => rfl,
      fun _ _ p => ⟨.con i,u,fun _ _ => some (.con i),fun _ => rfl,p⟩⟩⟩
  | @app w a b u x _ dx ihf ihx =>
    obtain ⟨t,fn⟩ := ihf m r f g y
    have sub := palette_closed t
    refine ⟨sub.2,extend_neutral fn (ihx m r f g sub.1).2 ?_⟩
    intro critical
    apply Classical.byContradiction
    intro no
    obtain ⟨j,bj,l,q,c,ok,fail⟩ := s m hk e f a sub.1 critical _
      (reindex (z := grid F hk e) dx r g) no
    have gl : Maps w (grid F (Nat.le_trans bj le) (pull e l)) (fun i => r (l i)) := by
      intro a v hv
      obtain ⟨w,eq⟩ := g hv
      exact ⟨w,funext fun i => congrFun eq (l i)⟩
    have z : Answer F P.alphabet h A (pull e l) a (fun i => x (r (l i))) :=
      (ihx bj _ (fit_pull f l) gl sub.1).2
    exact fail (z.2 (eligible critical) q c ok)
  | base _ ih =>
    obtain ⟨t,b⟩ := ih m r f g y
    exact ⟨t,answer_base b⟩
  | @lam w a b u _ ih =>
    have sub := palette_closed (P := P) (a := a) (b := b) y
    refine ⟨y,answer_lam ?_⟩
    intro x z active
    refine (ih hk r x m id (fit_extend f sub.1 z active) (hk := hk) ?_ sub.2).2
    intro t v hv
    cases hv with
    | old a =>
      obtain ⟨j,eq⟩ := g a
      exact ⟨.vs j,eq⟩
    | fresh => exact ⟨.vz,rfl⟩

end Matching.CallSource
