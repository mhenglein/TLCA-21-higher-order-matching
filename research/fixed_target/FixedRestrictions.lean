import FixedBounds

/-! The fixed targets, types, alphabets and number of rigid symbol
occurrences are properties of the literal inputs before normalization. -/
namespace Matching.Fixed

open Scan (O D P N)
open Adversary.Trim (C one)
open Adversary.Powers (Counts Model black nil dark up observe recognize numeral)
variable {Γ Δ : Ctx} {S : Ty}
open HOM.PCP (Input reduce Solution)
open Scan (One)
open TypedSpines (arrows)

def UnaryTarget (r : Problem) : Prop :=
  (∃ t, r.unknowns = [t] ∧ t.order = 5 ∧ One t) ∧
  r.result = D ∧ HEq r.rhs (succ (Γ := [])) ∧
  Uses [(D,1)] r.lhs ∧ Uses [(D,1)] r.rhs ∧ symbols r.lhs = [(D,1)]

def TwoTargets (r : GroundPair) : Prop :=
  r.ty.order = 5 ∧ One r.ty ∧ r.right₀ = base ∧ r.right₁ = .app succ base ∧
  Uses [(O,0),(D,1)] r.left₀ ∧ Uses [(O,0),(D,1)] r.left₁ ∧
  Uses [(O,0),(D,1)] r.right₀ ∧ Uses [(O,0),(D,1)] r.right₁

def BinaryTarget (r : Problem) : Prop :=
  (∃ t, r.unknowns = [t] ∧ t.order = 5 ∧ One t) ∧
  r.result = O ∧ HEq r.rhs (Scan.pair base (.app branch base) (Γ := [])) ∧
  Uses [(O,0),(P,2)] r.lhs ∧ Uses [(O,0),(P,2)] r.rhs

theorem skip_ok (K : Sig) : Uses K (skip (Γ := Γ)) := ⟨atom_ok,atom_ok⟩

theorem unary_target (p : Input) : UnaryTarget (unary p) := by
  have c : Uses [(D,1)] (succ (Γ := [O,C,U p])) := ⟨unary_ok,by simp⟩
  refine ⟨⟨_,rfl,new_order _,new_ok _⟩,rfl,HEq.rfl,?_,⟨unary_ok,by simp [unary]⟩,?_⟩
  · exact ⟨⟨church_ok,atom_ok,⟨church_ok,skip_ok _⟩,⟨church_ok,c⟩,atom_ok⟩,product_pure _ _⟩
  · change [(D,1)] ++ symbols (Q p) = [(D,1)]
    rw [Q,symbols_empty (product_pure [] _)]
    rfl

theorem first_ok {K : Sig} (h : (O,0) ∈ K) (p : Input) : Uses K (first (Q p)) :=
  ⟨⟨product_pure _ _,skip_ok _⟩,atom_ok,h⟩

theorem second_ok {K : Sig} (h : (O,0) ∈ K) (p : Input) {s : Tm [U p] D}
    (v : Uses K s) : Uses K (second (Q p) s) :=
  ⟨⟨product_pure _ _,skip_ok _⟩,⟨product_pure _ _,v⟩,atom_ok,h⟩

theorem two_targets (p : Input) : TwoTargets (two p) :=
  ⟨new_order _,new_ok _,rfl,rfl,first_ok (by simp) p,
   second_ok (by simp) p ⟨unary_ok,by simp⟩,⟨atom_ok,by simp⟩,
   ⟨unary_ok,by simp⟩,atom_ok,by simp⟩

theorem pair_ok {t u : Tm Γ O} (x : Uses [(O,0),(P,2)] t)
    (y : Uses [(O,0),(P,2)] u) : Uses [(O,0),(P,2)] (Scan.pair t u) :=
  ⟨⟨⟨⟨atom_ok,unary_ok⟩,by simp⟩,x⟩,y⟩

theorem branch_ok : Uses [(O,0),(P,2)] (branch (Γ := Γ)) :=
  ⟨⟨⟨atom_ok,unary_ok⟩,by simp⟩,atom_ok,by simp⟩

theorem binary_target (p : Input) : BinaryTarget (binary p) :=
  ⟨⟨_,rfl,new_order _,new_ok _⟩,rfl,HEq.rfl,
   pair_ok (first_ok (by simp) p) (second_ok (by simp) p branch_ok),
   pair_ok ⟨atom_ok,by simp⟩ ⟨branch_ok,atom_ok,by simp⟩⟩

end Matching.Fixed
