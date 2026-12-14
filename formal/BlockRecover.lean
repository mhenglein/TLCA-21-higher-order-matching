import BlockBind

/-! In a single bounded derivation the short-test hypothesis only
concerns direct arguments of active heads. The number of physical rows
does not increase under block selection or under a lambda. -/
namespace Matching.Block

open Rows CallSource CallDemand

variable {P : Problem} {F : Frame} {K : Sig} {U Γ : Ctx} {a b A : Ty}
  {n m p d k : Nat} {h : 2 ≤ d} {S : Space F P.alphabet h P.palette m p n}
  {e : Env F n Γ} {R : List (Entry F m)} {hk : n ≤ k}

def AllSmall (S : Space F K h U m p n) (A : Ty) (e : Env F n Γ)
    (a : Ty) (v : Fin n → F.Value a) :=
  ∀ ρ : Fin m → Fin m, Answers S A [] (pull e (select S ρ)) a (fun i => v (select S ρ i))

theorem weaken {r : Tests F m a} (u : Pick F K h A [] a r) (R : List (Entry F m)) :
    Pick F K h A R a r := by
  induction u with
  | base => exact .base
  | free _ ih => exact .free ih
  | given v _ ih =>
    obtain ⟨a,b,c,w⟩ := v
    exact .given ⟨a,b,c,.inl (w.resolve_right (by simp))⟩ ih

def Enough (S : Space F P.alphabet h P.palette m p n) (A : Ty) (hk : n ≤ k) :=
  ∀ {Γ : Ctx} (e : Env F n Γ) (R : List (Entry F m)), R.length ≤ A.arity →
    Context S A R e → ∀ t ∈ P.palette, Critical A t → ∀ v : Fin n → F.Value t,
      Admits F P.alphabet e t v (atBudget hk) → AllSmall S A e t v →
      Supported F P.alphabet h e t v

theorem recover (l : n ≤ d) (le : d ≤ k) (big : capacity F P.palette m ≤ p)
    (sample : Enough S A hk) {w : World F.Base k}
    {v : Fin w.n → F.Value a} {q : Bool} (z : Der P.alphabet F.interp k w a v q)
    (s : Fin n → Fin w.n) (f : Context S A R e) (b : R.length ≤ A.arity)
    (u : Maps w (grid F hk e) s) (y : (if q then a else Ty.atom a.result) ∈ P.palette) :
    a ∈ P.palette ∧ (if q then Answers S A R e else Block.Head S A e)
      a (fun i => v (s i)) := by
  induction z generalizing Γ R with
  | @var w a v x =>
    obtain ⟨j,eq⟩ := u x
    refine ⟨f.1 j.mem,?_⟩
    exact (congrArg (Block.Head S A e a) eq.symm).mp (head_variable f j)
  | @con _ a i z =>
    exact ⟨palette_symbol (P := P) z y,Or.inr ⟨.con i,z,
      fun _ _ => some (.con i),fun _ _ => some (.con i),
      fun _ => ⟨rfl,rfl,fun _ _ x => x⟩⟩⟩
  | @app w a t r x _ dx ihf ihx =>
    obtain ⟨ty,fn⟩ := ihf s f b u y
    have sub := palette_closed ty
    refine ⟨sub.2,head_apply fn (ihx s f b u sub.1).2 ?_⟩
    intro c
    apply sample e R b f a sub.1 c _ (reindex (z := grid F hk e) dx s u)
    intro ρ q hq
    let j := select S ρ
    have gl : Maps w (grid F hk (pull e j)) (fun i => s (j i)) := by
      intro b v g
      obtain ⟨z,eq⟩ := u g
      exact ⟨z,funext fun i => congrFun eq (j i)⟩
    have small : (shiftRoots R ρ).length ≤ A.arity := by simpa [shiftRoots] using b
    have z : Answers S A (shiftRoots R ρ) (pull e j) a (fun i => x (s (j i))) :=
      (ihx _ (reselect f (selected S ρ)) small gl sub.1).2
    exact z _ (weaken hq _)
  | base _ ih =>
    obtain ⟨t,z⟩ := ih s f b u y
    exact ⟨t,base_answer z⟩
  | @lam w a t r g ih =>
    have sub := palette_closed (P := P) (a := a) (b := t) y
    have pos := spare_position (Der.lam g) f l le s u y big
    refine ⟨y,lambda_case f sub.1 pos ?_⟩
    intro x z
    refine (ih hk s x id z b ?_ sub.2).2
    intro t v hv
    cases hv with
    | old a =>
      obtain ⟨j,eq⟩ := u a
      exact ⟨.vs j,eq⟩
    | fresh => exact ⟨.vz,rfl⟩

end Matching.Block
