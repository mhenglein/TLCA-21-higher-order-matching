import Directed

/-!
Which local interpolation tests are needed? At a state with a type
context and finitely many assignments, test only requested long goals.
A sample below a lambda may use another state. A renaming sends the old
variables and a position supplies the new one. A reverse renaming has
to restore the sample, not every possible assignment.
-/
namespace Matching.Samples

open Rows

variable {P : Problem} {b d : Nat} {a c : Ty} {F : Frame} {K : Sig}
  {h : 2 ≤ d} {Γ Δ : Ctx}

def Agree (F : Frame) (K : Sig) (h : 2 ≤ d) (a : Ty) (x y : F.Value a) :=
  Below F K h a x y ∧ Below F K h a y x

theorem same_value {x : F.Value a} (g : Inside F K h a x) : Agree F K h a x x :=
  ⟨reflexive g,reflexive g⟩

theorem rename_uses (u : Tm Γ a) (hu : Uses K u) (ρ : Ren Γ Δ) :
    Uses K (ren ρ u) := by
  induction u generalizing Δ with
  | var => trivial
  | con => exact hu
  | app _ _ ihf ihx => exact And.intro (ihf hu.1 _) (ihx hu.2 _)
  | lam _ ih => exact ih hu _

structure Chart (F : Frame) (b : Nat) where
  State : Type
  ctx : State → Ctx
  n : State → Nat
  fit : ∀ t, n t ≤ b
  row : ∀ t, Fin (n t) → Assignment F.Base (ctx t)
  need : State → Ty → Prop

namespace Chart
variable (G : Chart F b)

def Rep (K : Sig) (h : 2 ≤ d) (t : G.State) (a : Ty)
    (v : Fin (G.n t) → F.Value a) :=
  ∃ u : Tm (G.ctx t) a, Uses K u ∧
    ∀ i, Agree F K h a (v i) (eval F.interp (G.row t i) u)

/-- A neutral prefix is obtained from a variable or a symbol and
zero or more applications. No argument test is required in this definition. -/
inductive Prefix (K : Sig) (t : G.State) : Ty → Prop where
  | var {a : Ty} (x : Var (G.ctx t) a) : Prefix K t a
  | con {a : Ty} {i : Nat} (p : Allowed K a i) : Prefix K t a
  | app {a c : Ty} (p : Prefix K t (a ⇒ c)) : Prefix K t c

def TableOf (K : Sig) (h : 2 ≤ d) : Directed.Tests F b where
  State := G.State
  n := G.n
  fit := G.fit
  given t a v := ∃ x : Var (G.ctx t) a, ∀ i, v i = G.row t i x
  head t a v := G.Prefix K t a ∧ (G.need t (.atom a.result) → G.Rep K h t a v)
  long t a v := G.need t a → G.Rep K h t a v

def Transfer (t u : G.State) (s : Fin (G.n u) → Fin (G.n t))
    (ρ : Ren (G.ctx t) (G.ctx u)) :=
  ∀ j, ∀ {z}, ∀ x : Var (G.ctx t) z, G.row t (s j) x = G.row u j (ρ x)

/-- Rows of the second state must include every sampled assignment,
with the chosen argument and all variables of the second state correct. -/
def Fits (t : G.State) (a c : Ty) (R : Fin (G.n t) → F.Value a → Prop) :=
  ∃ u, G.need u c ∧ ∃ (s : Fin (G.n u) → Fin (G.n t))
    (ρ : Ren (G.ctx t) (G.ctx u)) (x : Var (G.ctx u) a)
    (τ : Ren (G.ctx u) (a :: G.ctx t)), G.Transfer t u s ρ ∧
    ∀ i y, R i y → ∃ j, s j = i ∧ G.row u j x = y ∧
      ∀ {z}, ∀ w : Var (G.ctx u) z, G.row u j w = extend y (G.row t i) (τ w)

def Body (K : Sig) (h : 2 ≤ d) (t : G.State) (a c : Ty)
    (f : Fin (G.n t) → F.Value (a ⇒ c)) (R : Fin (G.n t) → F.Value a → Prop) :=
  ∃ u : Tm (a :: G.ctx t) c, Uses K u ∧
    ∀ i y, R i y → Agree F K h c (f i y) (eval F.interp (extend y (G.row t i)) u)

def Local (K : Sig) (h : 2 ≤ d) (t : G.State) (a c : Ty) :=
  ∀ f : Fin (G.n t) → F.Value (a ⇒ c),
    (∀ i, Inside F K h (a ⇒ c) (f i)) →
    (∀ R, G.Fits t a c R → G.Body K h t a c f R) →
    G.Body K h t a c f (fun _ y => Inside F K h a y)

structure Rules (K : Sig) (h : 2 ≤ d) : Prop where
  inside : ∀ t i, ∀ {a}, ∀ x : Var (G.ctx t) a, Inside F K h a (G.row t i x)
  arg : ∀ t a c, G.Prefix K t (a ⇒ c) → G.need t (.atom c.result) → G.need t a
  abs : ∀ t a c, G.need t (a ⇒ c) → G.Local K h t a c

variable {G}

theorem free {t : G.State} (g : G.Fits t a c (fun _ y => Inside F K h a y)) :
    G.Local K h t a c :=
  fun _ _ p => p _ g

theorem shift {t u : G.State} {s : Fin (G.n u) → Fin (G.n t)}
    {ρ : Ren (G.ctx t) (G.ctx u)} (p : G.Transfer t u s ρ) :
    (G.TableOf K h).Shift t u s := by
  rintro z _ ⟨x,g⟩
  exact ⟨ρ x,fun j => (g (s j)).trans (p j x)⟩


theorem sample {t : G.State} {f : Fin (G.n t) → F.Value (a ⇒ c)}
    (p : ∀ u (s : Fin (G.n u) → Fin (G.n t)), (G.TableOf K h).Shift t u s →
      ∀ x, (G.TableOf K h).given u a x →
        (G.TableOf K h).long u c (fun j => f (s j) (x j)))
    (R : Fin (G.n t) → F.Value a → Prop) (g : G.Fits t a c R) :
    G.Body K h t a c f R := by
  obtain ⟨u,m,s,ρ,x,τ,e,r⟩ := g
  obtain ⟨v,hv,w⟩ := p u s (shift e) (fun j => G.row u j x) ⟨x,fun _ => rfl⟩ m
  refine ⟨ren τ v,rename_uses v hv τ,?_⟩
  intro i y hy
  obtain ⟨j,rfl,rfl,q⟩ := r i y hy
  rw [eval_ren]
  have z : @G.row u j = fun _ w => extend (G.row u j x) (G.row t (s j)) (τ w) := by
    funext _ w
    exact q w
  have z' := w j
  exact (congrArg (fun e : Assignment F.Base (G.ctx u) =>
    Agree F K h c (f (s j) (G.row u j x)) (eval F.interp e v)) z).mp z'

theorem lambda {t : G.State} (cl : G.Rules K h)
    {f : Fin (G.n t) → F.Value (a ⇒ c)} (g : ∀ i, Inside F K h (a ⇒ c) (f i))
    (p : G.Body K h t a c f (fun _ y => Inside F K h a y)) :
    G.Rep K h t (a ⇒ c) f := by
  obtain ⟨u,hu,w⟩ := p
  refine ⟨.lam u,hu,?_⟩
  intro i
  have m := (sides (term_below (.lam u) (show Uses K (.lam u) from hu)
    (G.row t i) (G.row t i) (fun x => reflexive (cl.inside t i x)))).1
  exact ⟨(diagonal (g i) m).mpr fun y vy => (w i y vy).1,
    (diagonal m (g i)).mpr fun y vy => (w i y vy).2⟩

theorem closed (cl : G.Rules K h) : (G.TableOf K h).Closed K h := by
  constructor
  · rintro t a _ ⟨x,q⟩
    refine ⟨.var x,fun _ => ⟨.var x,trivial,?_⟩⟩
    intro i
    rw [q i]
    exact same_value (cl.inside t i x)
  · intro t a i v
    exact ⟨.con v,fun _ => ⟨.con i,v,fun _ => (And.intro (constant_below v) (constant_below v))⟩⟩
  · rintro t a c f x ⟨s,g⟩ e
    refine ⟨.app s,fun m => ?_⟩
    obtain ⟨u,hu,p⟩ := g m
    obtain ⟨v,hv,q⟩ := e (cl.arg _ _ _ s m)
    exact ⟨.app u v,And.intro hu hv,fun i => ⟨(p i).1.2.2 _ _ (q i).1,
      (p i).2.2.2 _ _ (q i).2⟩⟩
  · intro t i v p
    exact p.2
  · intro t a c f inside test m
    have clean : (G.TableOf K h).Clean K h t := by
      rintro z _ ⟨x,q⟩ i
      rw [q i]
      exact cl.inside t i x
    exact lambda cl (inside clean) (cl.abs t a c m f (inside clean) (sample test))

def Roots (P : Problem) (G : Chart (frame P.rhs) b) :=
  ∀ a ∈ P.unknowns, ∃ t, G.need t a ∧ G.ctx t = [] ∧ 0 < G.n t

theorem close {t : G.State} {v : F.Value a} (e : G.ctx t = []) (g : 0 < G.n t)
    (r : G.Rep K h t a (fun _ => v)) :
    ∃ u : Tm [] a, Below F K h a v (F.denote u) := by
  obtain ⟨u,_,w⟩ := r
  let i : Fin (G.n t) := ⟨0,g⟩
  let ρ : Ren (G.ctx t) [] := fun {_} x => False.elim (by
    have hx := x.mem
    rw [e] at hx
    cases hx)
  refine ⟨ren ρ u,?_⟩
  unfold Frame.denote
  rw [eval_ren]
  have q : @G.row t i = fun _ x => F.env (ρ x) := by
    funext _ x
    have hx := x.mem
    rw [e] at hx
    cases hx
  have z := (w i).1
  rw [q] at z
  exact z

theorem recovers {G : Chart (frame P.rhs) b} (roots : Roots P G) :
    Directed.Recovers P (G.TableOf P.alphabet h) h := by
  intro a ha v p
  obtain ⟨t,m,e,g⟩ := roots a ha
  exact close e g (p t m)

theorem condition {G : Chart (frame P.rhs) b} (roots : Roots P G)
    (cl : G.Rules P.alphabet h) : LimitTest.Suffices P :=
  Directed.termination_condition (closed cl) (recovers roots)

end Chart
end Matching.Samples
