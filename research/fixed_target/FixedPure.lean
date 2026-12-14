import FixedIdentity
import ScanSignature

/-! Verify purity inside the generated syntax and exhibit witnesses
in the empty signature, even if the initial solution used other atoms. -/
namespace Matching.Fixed

open Scan (GT GV GTm mono O D N)
open TypedSpines (arrows)
variable {a b : GT} {g d : List GT} {Γ Δ : Ctx} {ts : List GT}
open Adversary.Trim (C one)
open Adversary.Powers (numeral)
open GroundConversion (ev emptyEnv)
variable {K : Nat → Type}
open Adversary.Powers (Counts up nil dark observe recognize join join_one)
variable {S : Ty}
open HOM.PCP (Input reduce Solution)
open Scan (One mono_one)

def Uses (K : Sig) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Prop
  | _, a, .var _ => One a
  | _, a, .con i => One a ∧ (a,i) ∈ K
  | _, _, .app f s => Uses K f ∧ Uses K s
  | _, _, @Tm.lam a _ _ u => One a ∧ Uses K u

theorem use_type {K : Sig} {t : Tm Γ S} (h : Uses K t) : One S := by
  induction t with
  | var => exact h
  | con => exact h.1
  | app _ _ ih _ => exact (ih h.1).2
  | lam _ ih => exact ⟨h.1,ih h.2⟩

theorem symbols_empty {t : Tm Γ S} (h : Uses [] t) : symbols t = [] := by
  induction t with
  | var => rfl
  | con => cases h.2
  | app _ _ l r => rw [symbols,l h.1,r h.2]; rfl
  | lam _ ih => exact ih h.2

theorem atom_ok : One O := rfl
theorem unary_ok : One D := ⟨atom_ok,atom_ok⟩
theorem church_ok : One C := ⟨unary_ok,unary_ok⟩
theorem new_ok (a : GT) : One (New a) := ⟨unary_ok,atom_ok,mono_one a⟩

theorem abstract_pure (K : Sig) (t : GTm g a) (x : Var Γ O) (f : Var Γ D)
    (ρ : Vars g Γ) : Uses K (abstractAt t x f ρ) := by
  induction t generalizing Γ with
  | var => exact mono_one _
  | a => exact atom_ok
  | c => exact unary_ok
  | app _ _ l r => exact ⟨l _ _ _,r _ _ _⟩
  | lam _ ih => exact ⟨mono_one _,ih _ _ _⟩

theorem witness_pure (v : GTm [] a) : Uses [] (witness v) :=
  ⟨unary_ok,atom_ok,abstract_pure _ _ _ _ _⟩

theorem row_pure (K : Sig) (t : GTm [a] .o) : Uses K (row t) :=
  ⟨unary_ok,atom_ok,⟨mono_one _,abstract_pure _ _ _ _ _⟩,
    ⟨new_ok _,unary_ok⟩,atom_ok⟩

theorem factor_pure (K : Sig) (r : HOM.Row ts) : Uses K (factor r) := by
  unfold factor calibrate
  split
  · exact row_pure _ _
  · exact ⟨⟨church_ok,unary_ok,atom_ok,unary_ok,⟨church_ok,unary_ok⟩,atom_ok⟩,row_pure _ _⟩

theorem product_pure (K : Sig) (rs : List (HOM.Row ts)) : Uses K (product rs) := by
  induction rs with
  | nil => exact ⟨unary_ok,atom_ok,unary_ok,atom_ok⟩
  | cons r _ ih =>
    exact ⟨⟨⟨church_ok,church_ok,unary_ok,church_ok,church_ok,unary_ok⟩,factor_pure _ r⟩,ih⟩

def PureSolution (P : Problem) := ∃ σ : Candidate P,
  Solves P σ ∧ ∀ {b} (i : Var P.unknowns b), Uses [] (σ i)

def PureIdentity (P : Problem) :=
  (∃ a, P.unknowns = [a] ∧ a.order = 5 ∧ One a) ∧
  P.result = C ∧ HEq P.rhs (identity (Γ := [])) ∧ Uses [] P.lhs ∧ Uses [] P.rhs

theorem pure_identity (p : Input) : PureIdentity (fixed p) :=
  ⟨⟨_,rfl,new_order (reduce p),new_ok _⟩,rfl,HEq.rfl,product_pure _ _,unary_ok,unary_ok⟩

theorem pure_alphabet (p : Input) : (fixed p).alphabet = [] := by
  obtain ⟨_,_,_,l,r⟩ := pure_identity p
  rw [Problem.alphabet,symbols_empty l,symbols_empty r]
  rfl

theorem pure_reduction (p : Input) : Solution p ↔ PureSolution (fixed p) := by
  constructor
  · intro k
    obtain ⟨v,h⟩ := (HOM.PCP.reduction_correct p).mp k
    refine ⟨push (witness v) empty,(solve_product _ _).mpr (fun r i => forward r v (h r i)),?_⟩
    intro b i
    cases i with
    | vz => exact witness_pure _
    | vs j => cases j
  · rintro ⟨σ,h,_⟩
    exact (reduction p).mpr ⟨σ,h⟩

end Matching.Fixed
