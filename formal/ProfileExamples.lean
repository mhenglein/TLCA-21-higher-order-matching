import ProfileSolve
import Constructor

/-! A positive and a negative reentry example at a bound variable,
a shared parameter at two base types, and a strict limit on completely
uniform replacement. -/
namespace Matching.Profile

open Matching.Examples

theorem opposite :
    Cellular.answer? Cellular.Constructor.positive = none ∧
    Cellular.answer? Cellular.Constructor.negative = none ∧
    answer? Cellular.Constructor.positive = some true ∧
    answer? Cellular.Constructor.negative = some false := by
  obtain ⟨y,n,_,_,a,b⟩ := Cellular.Constructor.missed
  have p : guard Cellular.Constructor.positive = true := rfl
  have q : guard Cellular.Constructor.negative = true := rfl
  refine ⟨a,b,?_,?_⟩
  · rw [answer?,ite_eq_left p,(auto p).mpr y]
  · rw [answer?,ite_eq_left q,Bool.eq_false_iff.mpr (fun e => n ((auto q).mp e))]

abbrev X := Relay 0 2 ⇒ A
abbrev Pair := A ⇒ A ⇒ B

def request (j : Nat) : Tm [X] A :=
  .app (.var .vz) (.lam (.app (.app (.var .vz) (.con j)) (.lam (.var .vz))))

def packed : Problem :=
  ⟨[X],B,.app (.app (.con 4 : Tm [X] Pair) (request 1)) (request 2),
    .app (.app (.con 4 : Tm [] Pair) (.app (.con 1 : Tm _ (A ⇒ A)) (.con 3)))
      (.app (.con 2 : Tm _ (A ⇒ A)) (.con 3))⟩

theorem shared :
    X.order = 5 ∧ (∀ r, ¬ FunctionRank packed r) ∧
    OrderWord.ht (nf packed.rhs) > 2 ∧ guard packed = true ∧ answer? packed = some true := by
  have h : guard packed = true := rfl
  have s : Solvable packed :=
    ⟨push (.lam (.app (.var .vz) (.lam (.lam (.app (.var (.vs .vz)) (.con 3))))) : Tm [] X)
      empty,conv_iff.mpr rfl⟩
  refine ⟨rfl,?_,by decide,h,?_⟩
  · intro r p
    have z : Visibility.allowed (countFunctions r) true X := p _ List.mem_cons_self
    have e : 2 + r 0 ≤ r 0 := z.1.1
    omega
  · rw [answer?,ite_eq_left h,(auto h).mpr s]

abbrev two := Focus.Repeat.twice
abbrev F := frame two
abbrev window := CallCode.focus 0 0 (nf two)
def again : Tm [] (Relay 0 1) := Demand.Reentry.again
def probe : Tm [] (Callback 0 1) := .lam (.app (.con 1 : Tm _ (A ⇒ A)) (.app (.var .vz) (.con 0)))

theorem erased_closed (t : Tm [] a) : Real F a (eval (headsOf F erased) F.env t) ∧
    Pure F a (eval (headsOf F erased) F.env t) :=
  ⟨.term erased t F.env (fun _ => .symbol _ _),
    closed t F.env (fun _ => .symbol _ _) (fun j => nomatch j)⟩

theorem no_default : ¬ ∃ u, Replaces window F (Relay 0 1) u := by
  rintro ⟨u,p⟩
  have h := erased_closed (defaultRelay (Γ := []) 0 1)
  have k := erased_closed again
  have b : F.read (u (F.denote probe)) 0 = some (.app A (.con 1) (.con 0)) :=
    p _ h.1 h.2 _ (denoted _ probe) 0 _ (.right .here) rfl
  have c : F.read (u (F.denote probe)) 0 = some (nf two) :=
    p _ k.1 k.2 _ (denoted _ probe) 0 _ .here rfl
  cases b.symm.trans c

end Matching.Profile
