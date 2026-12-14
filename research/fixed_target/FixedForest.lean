import FixedSeventhBits

/-! Ground constructor targets over one nullary, one unary and one
binary symbol. The positive criterion needs no bound on the order
or the arity of the unknown. -/
namespace Matching.Fixed.Forest

open Scan (O D P One)
open Adversary.Trim (C one)
open HOM.PCP (Input Solution)
variable {Γ Δ : Ctx} {S T : Ty}

inductive Goal where
  | a
  | c (x : Goal)
  | p (x y : Goal)
  deriving DecidableEq, Repr

def Small : Goal → Prop
  | .a => True
  | .c x => Small x
  | .p x y => x = .a ∧ y = .a

instance smallDec : (t : Goal) → Decidable (Small t)
  | .a => isTrue trivial
  | .c u => smallDec u
  | .p x y => inferInstanceAs (Decidable (x = .a ∧ y = .a))

def Easy : List Goal → Prop
  | [] => True
  | [x] => Small x
  | x :: y :: xs => ∀ t ∈ x :: y :: xs, t = .a

instance easyDec (ts : List Goal) : Decidable (Easy ts) := by
  match ts with
  | [] => exact isTrue trivial
  | [x] => exact smallDec x
  | x :: y :: xs => exact inferInstanceAs (Decidable (∀ t ∈ x :: y :: xs, t = .a))

def subs (t : Goal) : List Goal :=
  t :: match t with
    | .a => []
    | .c u => subs u
    | .p u v => subs u ++ subs v

theorem subs_self (t : Goal) : t ∈ subs t := by cases t <;> exact .head _

def tree (i : Nat) : Goal → Tm Γ (.atom i)
  | .a => .con 0
  | .c x => .app (.con 1) (tree i x)
  | .p x y => .app (.app (.con 2) (tree i x)) (tree i y)

abbrev lit := @tree []
abbrev ground := tree (Γ := []) 0
abbrev alphabet : Sig := [(O,0),(D,1),(P,2)]

theorem tree_sub (σ : Sub Γ Δ) (i : Nat) (t : Goal) : sub σ (tree i t) = tree i t := by
  induction t with
  | a => rfl
  | c _ ih => rw [tree,sub,ih]; rfl
  | p _ _ l r => rw [tree,sub,sub,l,r]; rfl

theorem unary_inv {x y : Tm [] O} (h : Conv (.app succ x) (.app succ y)) :
    Conv x y := by
  have e : Code.app O (.con 1) (nf x) = .app O (.con 1) (nf y) := h.same_nf
  exact conv_iff.mpr (Code.app.inj e).2.2

theorem c_inv (x : Tm [] O) (b : Goal) (h : Conv (.app succ x) (ground b)) :
    ∃ y, b = .c y ∧ Conv x (ground y) := by
  cases b with
  | a =>
    have e : Code.app O (.con 1) (nf x) = .con 0 := h.same_nf
    cases e
  | c y => exact ⟨y,rfl,unary_inv h⟩
  | p y z =>
    have e : Code.app O (.con 1) (nf x) =
      .app O (.app O (.con 2) (nf (ground y))) (nf (ground z)) := h.same_nf
    cases e

theorem p_inv (x y : Tm [] O) (b : Goal) (h : Conv (Scan.pair x y) (ground b)) :
    ∃ l r, b = .p l r ∧ Conv x (ground l) ∧ Conv y (ground r) := by
  cases b with
  | a =>
    have e : Code.app O (.app O (.con 2) (nf x)) (nf y) = .con 0 := h.same_nf
    cases e
  | c z =>
    have e : Code.app O (.app O (.con 2) (nf x)) (nf y) = .app O (.con 1) (nf (ground z)) :=
      h.same_nf
    cases e
  | p l r => exact ⟨l,r,rfl,Scan.pair_iff.mp h⟩

end Matching.Fixed.Forest
