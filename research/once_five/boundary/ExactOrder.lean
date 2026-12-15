import NormalInput
import FixedOnce

/-! Compare the two endpoints with the very same input predicate.
The negative endpoint is the repository's C208 using Takeshi Tsukada's
binary PCP reduction. The new decision proof does not use that reduction. -/
namespace Matching.OnceSix.Boundary
open Exposure (normal correct)
open OnceFive (count)
open OnceFive.Tests (top one C)
open Scan (One)
open MachineDiagonal (Program)
open HOM.PCP (Input Solution)

variable {Γ : Ctx} {a b : Ty} {n : Nat} {P : Problem}

/-- One unknown of exactly the stated order. The same target and
both occurrence counts apply on both sides of the threshold. -/
def Exact (n : Nat) (P : Problem) :=
  (∃ T, P.unknowns = [T] ∧ T.order = n ∧ One T) ∧
  P.result = C ∧ HEq P.rhs one ∧ Fixed.Uses [] P.lhs ∧ Fixed.Uses [] P.rhs ∧
  count (code P.lhs) = 1 ∧ count (nf P.lhs) = 1

theorem same_count (c : Code) : count c = Adversary.Marker.calls c := by
  induction c <;> simp_all only [count,Adversary.Marker.calls]

theorem old_exact (h : Fixed.Once.AtOne P) : Exact 7 P := by
  obtain ⟨⟨s,k,_,_,rfl⟩,u,l,r,w,z⟩ := h
  refine ⟨u,rfl,HEq.rfl,l,r,?_,?_⟩
  · rw [same_count]; exact w
  · rw [same_count]; exact z

theorem decision (o : n ≤ 6) (h : Exact n P) : Rigid.solve P = true ↔ Solvable P := by
  obtain ⟨⟨T,e,v,_⟩,_,_,_,_,_,z⟩ := h
  exact Rigid.solve_iff P ⟨⟨T,e,Nat.le_trans (Nat.le_of_eq v) o⟩,z⟩

theorem hard (d : Program) : ¬ ∀ P, Exact 7 P → Scan.Answers d P :=
  fun h => Fixed.Once.undecidable d (fun P z => h P (old_exact z))

/-- The positive conclusion is about an executable Boolean function
on the typed syntax. The negative conclusion uses the tape machine
and bit encoding from the fixed-target proof. -/
theorem threshold :
    (∀ n ≤ 6, ∀ P, Exact n P → (Rigid.solve P = true ↔ Solvable P)) ∧
    (∀ d : Program, ¬ ∀ P, Exact 7 P → Scan.Answers d P) :=
  ⟨fun _ z _ h => decision z h,hard⟩

theorem only_atom (t : Tm Γ a) (p : symbols t = [])
    (g : ∀ {b} (_ : Var Γ b), One b) :
    (Long t → One a → Fixed.Uses [] t) ∧
    (Head t → One a ∧ Fixed.Uses [] t) := by
  induction t with
  | var x => exact ⟨fun _ k => k,fun _ => ⟨g x,g x⟩⟩
  | con => cases p
  | lam t ih =>
    refine ⟨?_,by intro l; cases l⟩
    intro l k
    cases l with
    | lam l =>
      refine ⟨k.1,(ih p ?_).1 l k.2⟩
      intro _ i
      cases i with
      | vz => exact k.1
      | vs i => exact g i
  | @app Γ a b f t u v =>
    rw [symbols,List.append_eq_nil_iff] at p
    have step : Head (.app f t) → One b ∧ Fixed.Uses [] (.app f t) := by
      intro l
      cases l with
      | app hf ht =>
        obtain ⟨z,r⟩ := (u p.1 g).2 hf
        exact ⟨z.2,r,(v p.2 g).1 ht z.1⟩
    refine ⟨?_,step⟩
    intro l _
    cases l with
    | base h => exact (step h).2

theorem normal_class (h : Exact n P) (o : 3 ≤ n) :
    Exact n (normalizeLeft P) ∧ Long (normalizeLeft P).lhs ∧
      top (normalizeLeft P).lhs = n ∧ top (normalizeLeft P).rhs = 3 := by
  cases P with
  | mk Γ a t r =>
    obtain ⟨⟨T,e,v,u⟩,m,w,p,g,_,k⟩ := h
    change Γ = [T] at e
    change a = C at m
    subst Γ a
    change HEq r one at w
    have eq := eq_of_heq w
    subst r
    change Fixed.Uses [] t at p
    change count (nf t) = 1 at k
    obtain ⟨c,l⟩ := correct t
    have ctx : ∀ {b} (_ : Var [T] b), One b := by
      intro _ i
      cases i with
      | vz => exact u
      | vs i => cases i
    have pure := Fixed.symbols_empty p
    have q := (only_atom _ (normalized_pure t pure) ctx).1 l Fixed.church_ok
    have y : count (nf (normal t)) = 1 := c.same_nf ▸ k
    have z : count (code (normal t)) = 1 := (Tally.long_code _).1 l ▸ y
    have v' := exact_top t pure k (show C.order ≤ T.order by rw [v]; exact o)
    exact ⟨⟨⟨T,rfl,v,u⟩,rfl,HEq.rfl,q,g,z,y⟩,l,v'.trans v,rfl⟩

def longTask (p : Input) := normalizeLeft (Fixed.Once.task p)

/-- A typed, computable normalization after the original reduction.
Only the original printer has the machine-level encoding proof here. -/
theorem long_reduction (p : Input) :
    Exact 7 (longTask p) ∧ Long (longTask p).lhs ∧
    top (longTask p).lhs = 7 ∧ top (longTask p).rhs = 3 ∧
    (Solution p ↔ Solvable (longTask p)) := by
  obtain ⟨h,l,x,y⟩ := normal_class (old_exact (Fixed.Once.restricted p)) (by decide)
  exact ⟨h,l,x,y,(Fixed.Once.reduction p).trans (same_answer _).symm⟩

end Matching.OnceSix.Boundary
