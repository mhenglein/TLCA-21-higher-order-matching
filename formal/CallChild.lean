import CallInputs

/-! A failure to produce one common term must reach an argument of
the selected head. The argument can itself be retained at every budget.
Keep readback probes separate from the possible sources. -/
namespace Matching.CallSource

open Rows CallDemand

variable {F : Frame} {K : Sig} {Γ Δ : Ctx} {a b : Ty} {d n : Nat} {h : 2 ≤ d}
  {e : Env F n Γ} {H : Columns F n} {p : Slots n} {c : Letters n}

/-- A direct argument of a curried type. -/
inductive Domain : Ty → Ty → Prop
  | first {a b : Ty} : Domain a (a ⇒ b)
  | later {a b t : Ty} : Domain a b → Domain a (t ⇒ b)

theorem smaller (r : Domain a b) : a.order < b.order := by
  induction r with
  | first => exact Nat.le_max_left _ _
  | later _ ih => exact Nat.lt_of_lt_of_le ih (Nat.le_max_right _ _)

theorem original {q : Fin n → Query F a} {x : Fin n → F.Value b}
    (m : inputs F a q b x) : Domain b a := by
  induction a with
  | atom => exact False.elim m
  | arr _ _ _ ih =>
    rcases m with ⟨rfl,_⟩ | z
    · exact .first
    · exact .later (ih z)

def Model (F : Frame) (K : Sig) (h : 2 ≤ d) (e : Env F n Γ) :=
  ∀ i, InModel F K h (e i)

theorem stacked {q : Fin n → Query F a} (m : Model F K h e)
    (g : ∀ i, Valid F K h a (q i)) : Model F K h (assign F a q e) := by
  induction a generalizing Γ with
  | atom => exact m
  | arr _ _ _ ih =>
    exact ih (fun i => model_extend (m i) (g i).1) (fun i => (g i).2)

def Supported (F : Frame) (K : Sig) (h : 2 ≤ d) (e : Env F n Γ)
    (a : Ty) (v : Fin n → F.Value a) :=
  ∃ t : Tm Γ a, Uses K t ∧ ∀ i, Below F K h a (v i) (valuesAt F e t i)

def Failure (F : Frame) (K : Sig) (h : 2 ≤ d) (H : Columns F n)
    (e : Env F n Γ) (a : Ty) (v : Fin n → F.Value a) :=
  Model F K h e ∧ Ready F H e ∧ Admits F K e a v none ∧ ¬ Supported F K h e a v

theorem supported_app {f : Fin n → F.Value (a ⇒ b)} {x : Fin n → F.Value a}
    (s : Supported F K h e (a ⇒ b) f) (t : Supported F K h e a x) :
    Supported F K h e b (fun i => f i (x i)) := by
  obtain ⟨u,hu,pu⟩ := s
  obtain ⟨w,hw,pw⟩ := t
  exact ⟨.app u w,And.intro hu hw,fun i => (pu i).2.2 _ _ (pw i)⟩

theorem from_head {v : Fin n → F.Value a} (g : Driven F K none H e a v)
    (r : Domain b a) : ∃ t, (∃ w, H t w) ∧ Domain b t := by
  induction g with
  | head _ z => exact ⟨_,⟨_,z⟩,r⟩
  | app _ _ ih => exact ih (.later r)

/-- The failure is on an actual argument in the selected spine. -/
theorem bad_argument {v : Fin n → F.Value a} (m : Model F K h e) (r : Ready F H e)
    (g : Driven F K none H e a v) (no : ¬ Supported F K h e a v) :
    ∃ t b, (∃ w, H t w) ∧ Domain b t ∧ ∃ x, Failure F K h H e b x := by
  induction g with
  | head x _ => exact (no ⟨.var x,trivial,fun i => reflexive (m i x)⟩).elim
  | @app a b f x u z ih =>
    by_cases s : Supported F K h e (a ⇒ b) f
    · obtain ⟨t,w,j⟩ := from_head u (Domain.first (a := a))
      exact ⟨t,a,w,j,x,m,r,z,fun p => no (supported_app s p)⟩
    · exact ih s

/-- Add only the probes encountered at lambda steps of the path. -/
inductive Probes (F : Frame) {n : Nat} {Γ : Ctx} (e : Env F n Γ) :
    {Δ : Ctx} → Env F n Δ → Prop
  | same : Probes F e e
  | more {Δ : Ctx} {u : Env F n Δ} (z : Probes F e u) (a : Ty) (p : Slots n) :
      Probes F e (extendAt F a p u)

theorem probes_trans {Ω : Ctx} {u : Env F n Δ} {w : Env F n Ω}
    (s : Probes F e u) (t : Probes F u w) : Probes F e w := by
  induction t with
  | same => exact s
  | more _ a p ih => exact .more ih a p

theorem next_child {a : Ty} (m : Model F K h e) (r : Ready F H e)
    (i : Fin n) (o : Origin F K none H e a p c) :
    ∃ (Δ : Ctx) (u : Env F n Δ), Probes F e u ∧ Δ.length ≤ Γ.length + (c i).binders ∧
      ∃ t b, (∃ w, H t w) ∧ Domain b t ∧ ∃ x, Failure F K h H u b x := by
  induction o with
  | @stop Γ e p c j v g ok no =>
    refine ⟨Γ,e,.same,Nat.le_add_right _ _,bad_argument m r g ?_⟩
    rintro ⟨t,ht,z⟩
    exact no ⟨t,ht,fun y => (observe F K h _).1 _ _ (z y) (p y) _ (ok y)⟩
  | left _ ih =>
    obtain ⟨Δ,u,s,l,z⟩ := ih m r
    exact ⟨Δ,u,s,Nat.le_trans l (Nat.add_le_add_left (Nat.le_max_left _ _) _),z⟩
  | right _ ih =>
    obtain ⟨Δ,u,s,l,z⟩ := ih m r
    exact ⟨Δ,u,s,Nat.le_trans l (Nat.add_le_add_left (Nat.le_max_right _ _) _),z⟩
  | @body Γ e p c a b _ ih =>
    have l : Model F K h (extendAt F a p e) := fun j =>
      model_extend (m j) (probe F K h a (p j))
    obtain ⟨Δ,u,s,w,z⟩ := ih l (under r a p)
    refine ⟨Δ,u,probes_trans (.more .same a p) s,?_,z⟩
    simpa only [Code.binders,List.length_cons,Nat.succ_add,Nat.add_succ] using w

end Matching.CallSource
