import BlockTests

/-! Reuse one coordinate at a passive lambda. Every older variable
reading that same typed coordinate must be renamed to the new binder.
The choice of renaming is independent of the input and row. -/
namespace Matching.Block

open Rows CallDemand CallSource

variable {F : Frame} {K : Sig} {U Γ : Ctx} {a b A : Ty}
  {n m p d : Nat} {h : 2 ≤ d} {S : Space F K h U m p n}
  {e : Env F n Γ} {R : List (Entry F m)} {v : Fin n → F.Value a}

def Changed (S : Space F K h U m p n) (a : Ty) (j : Fin p) (i l : Fin n) :=
  S.label l = S.label i ∧ ∀ b k, (b ≠ a ∨ k ≠ j) → S.get b k l = S.get b k i

theorem redirect_one (r : Context S A R e) (a : Ty) (j : Fin p) (x : Var Γ b) :
    ∃ z : Var (a :: Γ) b, ∀ i l, Changed S a j i l →
      e l x = extend (S.get a j l) (e i) z := by
  rcases r.2 x with ⟨k,eq⟩ | ⟨v,_,eq⟩
  · by_cases ty : b = a
    · subst b
      by_cases same : k = j
      · subst k; exact ⟨.vz,fun _ l _ => eq l⟩
      · exact ⟨.vs x,fun i l w => (eq l).trans ((w.2 _ _ (.inr same)).trans (eq i).symm)⟩
    · exact ⟨.vs x,fun i l w => (eq l).trans ((w.2 _ _ (.inl ty)).trans (eq i).symm)⟩
  · exact ⟨.vs x,fun i l w => (eq l).trans ((congrArg v w.1).trans (eq i).symm)⟩

theorem redirect (r : Context S A R e) (a : Ty) (j : Fin p) :
    ∃ τ : Ren (a :: Γ) (a :: Γ), ∀ i l, Changed S a j i l →
      ∀ {b} (x : Var (a :: Γ) b),
        extend (S.get a j l) (e l) x = extend (S.get a j l) (e i) (τ x) := by
  let τ : Ren (a :: Γ) (a :: Γ) := fun {_} x =>
    match x with
    | .vz => .vz
    | .vs v => Classical.choose (redirect_one r a j v)
  refine ⟨@τ,?_⟩
  intro i l w b x
  cases x with
  | vz => rfl
  | vs v => exact Classical.choose_spec (redirect_one r a j v) i l w

theorem rebind {f : Fin n → F.Value (a ⇒ b)} (r : Context S A R e) (t : a ∈ U)
    {j : Fin p} (z : Free S f j) {q : Tests F m b}
    (y : MeetsTest S (fun i => extend (S.get a j i) (e i)) b
      (fun i => f i (S.get a j i)) q) :
    MeetsTest S e (a ⇒ b) f (fun g u => Passive F K h a u.1 ∧ q g u.2) := by
  obtain ⟨w,u,k⟩ := y
  obtain ⟨τ,eq⟩ := redirect r a j
  refine ⟨.lam (ren τ w),Samples.rename_uses w u τ,?_⟩
  intro i x gx ok c hit
  obtain ⟨l,g,val,others⟩ := S.put _ t j i x.1 ok.1
  have src := z i l g.symm (fun a ne b => (others b a (.inr ne)).symm) x gx c hit
  have ql := k l x.2 gx.2 (by rw [g]; exact ok.2)
  have p : ask F b (f l (S.get a j l)) x.2 = some c := by
    rw [val]
    exact src
  have yes := ql c p
  change ask F b (eval F.interp (extend x.1 (e i)) (ren τ w)) x.2 = some c
  rw [eval_ren,← val]
  have same : (fun {_} v => extend (S.get a j l) (e i) (τ v) : Assignment F.Base (a :: Γ)) =
      (extend (S.get a j l) (e l) : Assignment F.Base (a :: Γ)) := by
    funext b v
    exact (eq i l ⟨g,others⟩ v).symm
  rw [same]
  exact yes

theorem lambda_case {f : Fin n → F.Value (a ⇒ b)} (r : Context S A R e) (t : a ∈ U)
    (z : ∃ j, Free S f j)
    (ih : ∀ x : Fin n → F.Value a, Context S A R (fun i => extend (x i) (e i)) →
      Answers S A R (fun i => extend (x i) (e i)) b (fun i => f i (x i))) :
    Answers S A R e (a ⇒ b) f := by
  intro q test
  cases test with
  | free w =>
    obtain ⟨j,p⟩ := z
    exact rebind r t p (ih _ (passive_extend r t j) _ w)
  | @given _ _ q x y w =>
    obtain ⟨t',u,g⟩ := ih _ (active_extend r t y) _ w
    refine ⟨.lam t',u,?_⟩
    intro i q' hq z
    have eq := g i q'.2 hq.2 z.2
    change Keeps F b (f i q'.1) (eval F.interp (extend q'.1 (e i)) t') q'.2
    rw [z.1]
    exact eq

end Matching.Block
