import FixedSeventhBits

/-! A ground observation without ground syntax. Pure terms of Church
type always denote a numeral, also inside higher-order tests. -/
namespace Matching.Fixed.Observation

open Scan (N O D P)
open HOM.PCP (Input Solution)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty}
open Scan (One)
open Adversary.Powers (numeral)
open Adversary.Powers (power Counts dark up observe recognize eval_numeral)

def Total : (a : Ty) → Val N a → Val Counts a → Prop
  | .atom _, x, y => y = some x
  | a ⇒ b, f, g => ∀ x y, Total a x y → Total b (f x) (g y)

theorem total_term (t : Tm Γ S) (v : Uses [] t)
    (e : Assignment N Γ) (g : Assignment Counts Γ)
    (h : ∀ {a} (i : Var Γ a), Total a (e i) (g i)) :
    Total S (eval colors e t) (eval dark g t) := by
  induction t with
  | var j => exact h j
  | con => cases v.2
  | app _ _ l r => exact l v.1 e g h _ _ (r v.2 e g h)
  | lam _ ih =>
    intro x y a
    apply ih v.2 (extend x e) (extend y g)
    intro _ i
    cases i with
    | vz => exact a
    | vs i => exact h i

def count (q : Tm [] C) : Nat := value q Nat.succ (0 : Nat)

theorem total_count (q : Tm [] C) (v : Uses [] q) : observe q = some (count q) := by
  have h : Total D Nat.succ up := by
    intro x y e
    change y = some x at e
    subst y
    rfl
  exact total_term q v Scan.Empty Adversary.Powers.nil (fun i => nomatch i)
    _ _ h (0 : Nat) (some 0) rfl

theorem canonical (q : Tm [] C) (v : Uses [] q) : Conv q (numeral (count q)) :=
  recognize.mp (total_count _ v)

theorem matches_iff (q : Tm [] C) (v : Uses [] q) (n : Nat) :
    Conv q (numeral n) ↔ count q = n := by
  rw [← recognize,total_count q v]
  exact Option.some.injEq _ _ |>.to_iff

def Detects (n : Nat) (f g : Tm [] S) :=
  ∃ z : Tm [] (S ⇒ C), Uses [] z ∧
    Conv (.app z f) (numeral n) ∧ ¬ Conv (.app z g) (numeral n)

def EqAt (n : Nat) (f g : Tm [] S) :=
  ∀ z : Tm [] (S ⇒ C), Uses [] z →
    (Conv (.app z f) (numeral n) ↔ Conv (.app z g) (numeral n))

theorem eqAt_iff (n : Nat) (f g : Tm [] S) :
    EqAt n f g ↔ ¬ Detects n f g ∧ ¬ Detects n g f := by
  constructor
  · exact fun h => ⟨fun ⟨z,e,a,b⟩ => b ((h z e).mp a),fun ⟨z,e,a,b⟩ => b ((h z e).mpr a)⟩
  · rintro ⟨p,q⟩ z e
    exact ⟨fun a => Classical.byContradiction fun b => p ⟨z,e,a,b⟩,
      fun a => Classical.byContradiction fun b => q ⟨z,e,a,b⟩⟩

end Matching.Fixed.Observation
