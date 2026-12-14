import ForkProjection

/-! A binary term can combine two answers on every row where it
keeps a successful diagonal. It suffices to service the rows where it
is literally the first projection and, separately, the second. -/
namespace Matching.Fork

open Rows CallDemand CallSource

variable {F : Frame} {K : Sig} {d i n : Nat} {h : 2 ≤ d} {Γ : Ctx}
  {e : Env F n Γ} {p : Slots n} {c : Letters n}
  {f : Tm Γ (Binary i)} {x : Fin n → F.Base i}

def Covers (F : Frame) (K : Sig) (e : Env F n Γ) (i : Nat) (p : Slots n)
    (c : Letters n) (r : Fin n → Prop) :=
  ∃ t : Tm Γ (.atom i), Uses K t ∧
    ∀ j, r j → F.read (valuesAt F e t j) (p j) = some (c j)

def Preserves (F : Frame) (e : Env F n Γ) (p : Slots n) (c : Letters n)
    (f : Tm Γ (Binary i)) (x : Fin n → F.Base i) :=
  ∀ j, F.read (valuesAt F e f j (x j) (x j)) (p j) = some (c j)

theorem combine (fit : 3 ≤ d) (m : Model F K h e) (u : Uses K f)
    (v : ∀ j, Inside F K h (.atom i) (x j))
    (hit : ∀ j, F.read (x j) (p j) = some (c j)) (ok : Preserves F e p c f x)
    (l : Covers F K e i p c (fun j => valuesAt F e f j = (fun a _ => a)))
    (r : Covers F K e i p c (fun j => valuesAt F e f j = (fun _ b => b))) :
    Built F K e (.atom i) p c := by
  obtain ⟨a,ua,la⟩ := l
  obtain ⟨b,ub,rb⟩ := r
  refine ⟨.app (.app f a) b,And.intro (And.intro u ua) ub,?_⟩
  intro j
  change F.read (valuesAt F e f j (valuesAt F e a j) (valuesAt F e b j)) (p j) = some (c j)
  apply Classical.byContradiction
  intro miss
  rcases projection fit (model_eval (m j) u) (v j)
      (model_eval (m j) ua) (model_eval (m j) ub) (hit j) (ok j) miss with g | g
  · exact miss (by rw [show valuesAt F e f j = _ from g]; exact la j g)
  · exact miss (by rw [show valuesAt F e f j = _ from g]; exact rb j g)

theorem split (fit : 3 ≤ d) (m : Model F K h e) (u : Uses K f)
    (v : ∀ j, Inside F K h (.atom i) (x j))
    (hit : ∀ j, F.read (x j) (p j) = some (c j)) (ok : Preserves F e p c f x) :
    Built F K e (.atom i) p c ↔
      Covers F K e i p c (fun j => valuesAt F e f j = (fun a _ => a)) ∧
      Covers F K e i p c (fun j => valuesAt F e f j = (fun _ b => b)) := by
  constructor
  · rintro ⟨t,z,w⟩
    exact ⟨⟨t,z,fun j _ => w j⟩,⟨t,z,fun j _ => w j⟩⟩
  · exact fun b => combine fit m u v hit ok b.1 b.2

def Minimal (F : Frame) (K : Sig) (e : Env F n Γ) (i : Nat) (p : Slots n) (c : Letters n) :=
  ¬ Built F K e (.atom i) p c ∧ ∀ j, Covers F K e i p c (fun k => k ≠ j)

theorem uniform_projection (fit : 3 ≤ d) (m : Model F K h e) (u : Uses K f)
    (v : ∀ j, Inside F K h (.atom i) (x j))
    (hit : ∀ j, F.read (x j) (p j) = some (c j)) (ok : Preserves F e p c f x)
    (bad : Minimal F K e i p c) :
    (∀ j, valuesAt F e f j = (fun a _ => a)) ∨
    (∀ j, valuesAt F e f j = (fun _ b => b)) := by
  have all (r : Fin n → Prop) (no : ¬ Covers F K e i p c r) (j) : r j := by
    apply Classical.byContradiction
    intro neg
    obtain ⟨t,z,g⟩ := bad.2 j
    exact no ⟨t,z,fun k h => g k (fun eq => neg (eq ▸ h))⟩
  by_cases l : Covers F K e i p c (fun j => valuesAt F e f j = (fun a _ => a))
  · exact .inr (all _ (fun r => bad.1 (combine fit m u v hit ok l r)))
  · exact .inl (all _ l)

end Matching.Fork
