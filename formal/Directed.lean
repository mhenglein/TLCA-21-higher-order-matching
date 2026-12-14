import LimitTest

/-!
A family of tests may vary with the binding context. The tests on
given variables, on neutral prefixes and on long forms need not agree.
Only the number of positions per test is bounded. The one-world
search covers every rejection by these tests at some finite stage.
-/
namespace Matching.Directed

open Rows

variable {P : Problem} {k b d : Nat} {a : Ty} {F : Frame} {K : Sig} {h : 2 ≤ d}

structure Tests (F : Frame) (b : Nat) where
  State : Type
  n : State → Nat
  fit : ∀ t, n t ≤ b
  given : ∀ t, Columns F (n t)
  head : ∀ t, Columns F (n t)
  long : ∀ t, Columns F (n t)

namespace Tests
variable (T : Tests F b)

/-- If all admissible assumptions are inside the comparison model,
we may test only functions valued there at an abstraction. -/
def Clean (K : Sig) (h : 2 ≤ d) (t : T.State) :=
  ∀ {a} {v : Fin (T.n t) → F.Value a}, T.given t a v → ∀ i, Inside F K h a (v i)

def Shift (t u : T.State) (s : Fin (T.n u) → Fin (T.n t)) :=
  ∀ {a} {v : Fin (T.n t) → F.Value a}, T.given t a v →
    T.given u a (fun i => v (s i))

structure Closed (K : Sig) (h : 2 ≤ d) : Prop where
  var : ∀ t a v, T.given t a v → T.head t a v
  symbol : ∀ t a i, Allowed K a i → T.head t a (fun _ => F.interp a i)
  app : ∀ t a c (f : Fin (T.n t) → F.Value (a ⇒ c)) x,
    T.head t (a ⇒ c) f → T.long t a x → T.head t c (fun i => f i (x i))
  base : ∀ t i v, T.head t (.atom i) v → T.long t (.atom i) v
  lam : ∀ t a c (f : Fin (T.n t) → F.Value (a ⇒ c)),
    (T.Clean K h t → ∀ i, Inside F K h (a ⇒ c) (f i)) →
    (∀ u (s : Fin (T.n u) → Fin (T.n t)), T.Shift t u s →
      ∀ x, T.given u a x → T.long u c (fun i => f (s i) (x i))) →
    T.long t (a ⇒ c) f

variable {T}

theorem cover {w : World F.Base k} {v : Fin w.n → F.Value a} {q : Bool}
    (cl : T.Closed K h) (ld : d ≤ k) (lb : b ≤ k) (p : Der K F.interp k w a v q)
    (t : T.State) (r : Fin (T.n t) → Fin w.n)
    (g : ∀ {c} {x : Fin w.n → F.Value c}, w.given c x → T.given t c (fun i => x (r i))) :
    (if q then T.long t else T.head t) a (fun i => v (r i)) := by
  induction p generalizing t with
  | var e => exact cl.var _ _ _ (g e)
  | con e => exact cl.symbol _ _ _ e
  | app _ _ ihf ihx => exact cl.app _ _ _ _ _ (ihf t r g) (ihx t r g)
  | base _ ih => exact cl.base _ _ _ (ih t r g)
  | @lam w a c f l ih =>
    apply cl.lam
    · intro clean i
      exact inside_at ld (Der.lam l) (r i) (fun hx => clean (g hx) i)
    · intro u s hs x hx
      refine ih (Nat.le_trans (T.fit u) lb) (fun i => r (s i)) x u id ?_
      intro e y hy
      cases hy with
      | old p => exact hs (g p)
      | fresh => exact hx

end Tests

variable (P)

def Passes (T : Tests (frame P.rhs) b)
    (e : Assignment (frame P.rhs).Base P.unknowns) :=
  ∀ {a} (x : Var P.unknowns a) (t : T.State), T.long t a (fun _ => e x)

def Separates (T : Tests (frame P.rhs) b) :=
  ¬ ∃ e : Assignment (frame P.rhs).Base P.unknowns, Reads P e ∧ Passes P T e

variable {P} {T : Tests (frame P.rhs) b}

theorem passes_of_retains {hk : 1 ≤ k} (cl : T.Closed P.alphabet h)
    (ld : d ≤ k) (lb : b ≤ k) {e : Assignment (frame P.rhs).Base P.unknowns}
    (p : Retains P hk e) : Passes P T e := by
  intro a x t
  exact Tests.cover cl ld lb (p x) t (fun _ => (0 : Fin 1)) (fun g => False.elim g)

theorem excludes (cl : T.Closed P.alphabet h) (no : Separates P T) (hk : 1 ≤ k)
    (ld : d ≤ k) (lb : b ≤ k) :
    ¬ ∃ e : Assignment (frame P.rhs).Base P.unknowns, Reads P e ∧ Retains P hk e := by
  rintro ⟨e,r,p⟩
  exact no ⟨e,r,passes_of_retains cl ld lb p⟩


/-- Ordinary relation systems use one predicate in all three roles. -/
abbrev uniform (F : Frame) (R : System F.Base b) : Tests F b where
  State := R.Obj
  n := R.n
  fit := R.small
  given := fun t a => Lift R a t
  head := fun t a => Lift R a t
  long := fun t a => Lift R a t

theorem uniform_closed (h : 2 ≤ d) (R : System F.Base b) (hc : Respects R K F.interp) :
    (uniform F R).Closed K h := by
  refine ⟨fun _ _ _ e => e,fun t _ _ e => hc e t,fun _ _ _ _ _ f x => invoke f x,
    fun _ _ _ p => p,?_⟩
  intro t a c f _ test
  change Lift R (a ⇒ c) t f
  rw [Lift]
  intro u s hs x hx
  exact test u s (fun p => pull hs p) x hx

/-- A single test state is enough to refute a fixed budget, after
possibly increasing the number of positions. -/
theorem rejection (P : Problem) (h : 2 ≤ d) :
    (∃ b, ∃ T : Tests (frame P.rhs) b, T.Closed P.alphabet h ∧ Separates P T) ↔
      ∃ k, OneWorld.refutes P k = true := by
  constructor
  · rintro ⟨b,T,cl,n⟩
    apply (Packing.rejection P).mpr
    have l := Nat.le_max_left d b
    have hk : 1 ≤ max d b := Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans h l)
    exact ⟨_,hk,excludes cl n hk l (Nat.le_max_right d b)⟩
  · rintro ⟨k,n⟩
    obtain ⟨S,ok,neg⟩ := OneWorld.refutes_iff.mp n
    refine ⟨k+1,uniform _ (OneWorld.system ok),
      uniform_closed h _ (OneWorld.respects ok),?_⟩
    intro e
    have e' := (OneWorld.retained_iff ok).mpr e
    exact Bool.false_ne_true (neg.symm.trans e')

def Recovers (P : Problem) (T : Tests (frame P.rhs) b) (h : 2 ≤ d) :=
  ∀ {a}, a ∈ P.unknowns → ∀ v,
    (∀ t, T.long t a (fun _ => v)) →
    ∃ u : Tm [] a, Below (frame P.rhs) P.alphabet h a v ((frame P.rhs).denote u)

theorem exact_budget (cl : T.Closed P.alphabet h) (recov : Recovers P T h)
    (hk : 1 ≤ k) (ld : d ≤ k) (lb : b ≤ k) :
    Solvable P ↔ ∃ e : Assignment (frame P.rhs).Base P.unknowns,
      Reads P e ∧ Retains P hk e := by
  constructor
  · intro s
    obtain ⟨e,r,g⟩ := simultaneous s
    exact ⟨e,read_of_win r,g k hk⟩
  · rintro ⟨e,r,p⟩
    have good : Passes P T e := passes_of_retains cl ld lb p
    obtain ⟨σ,q⟩ := pack_above (F := frame P.rhs) e (h := h) (K := P.alphabet)
      (fun x => recov x.mem _ (good x))
    exact ⟨σ,realize r σ q⟩

theorem termination_condition (cl : T.Closed P.alphabet h) (recov : Recovers P T h) :
    LimitTest.Suffices P := by
  intro e read universal
  have ld := Nat.le_max_left d b
  have hk : 1 ≤ max d b := Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans h ld)
  exact (exact_budget cl recov hk ld (Nat.le_max_right _ _)).mpr
    ⟨e,read,(LimitTest.universal_iff e).mp universal _ hk⟩

def solve (P : Problem) {T : Tests (frame P.rhs) b} (cl : T.Closed P.alphabet h)
    (recov : Recovers P T h) : Bool :=
  LimitTest.solve P (termination_condition cl recov)

theorem correct (cl : T.Closed P.alphabet h) (recov : Recovers P T h) :
    solve P cl recov = true ↔ Solvable P :=
  LimitTest.correct (termination_condition cl recov)

end Matching.Directed
