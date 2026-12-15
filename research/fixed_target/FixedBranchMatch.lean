import FixedBranchRows

/-! # One pure equation with the identity child as its target

The extended rows supply full depth information. The literal
queries use Tsukada's PCP encoding unchanged. -/
namespace Matching.Fixed.Functional.Branch
open Adversary.Powers (Counts dark nil)
open Adversary.Trim (C one)
open Scan (N GT GV GTm O D One mono)
open GroundConversion (ev emptyEnv)
open HOM.Unary
open HOM.TwoValued (check_app)
open HOM.PCP (Input Solution)
open Child (Row P J goal green pin read)
variable {Γ : Ctx} {S : Ty} {K : Nat → Type} {g : List GT} {t : GT} {L : Type}

open HOM.PCP (alphabet constraints reduce mem_alphabet)

abbrev B (i : Input) := T (alphabet i)

def lhs (i : Input) : Tm [B i] P :=
  Child.pack (setOfRows (alphabet i) (reduce i).equations)

def equation (i : Input) : Problem := ⟨[B i],P,lhs i,J⟩

theorem pure_marker : Uses [] (markerFn (Γ := Γ)) :=
  ⟨atom_ok,⟨unary_ok,atom_ok⟩,atom_ok,atom_ok⟩

theorem pure_add (ls : List L) (s : GTm [] (Pattern ls)) : Uses [] (add ls s) := by
  have m : Uses [] (dispatch ls) :=
    ⟨new_ok _,new_ok _,atom_ok,⟨unary_ok,atom_ok⟩,
      ⟨⟨⟨new_ok (Pattern ls),pure_marker⟩,atom_ok⟩,unary_ok,atom_ok⟩,
      ⟨new_ok _,pure_marker⟩,atom_ok⟩
  exact ⟨⟨uses_weaken m,uses_weaken (witness_pure _)⟩,new_ok _⟩

theorem pure_line (ls : List L) (r : HOM.Row (HOM.parameters ls)) : Uses [] (line ls r) := by
  have a : Uses [] showFactor :=
    ⟨church_ok,atom_ok,⟨unary_ok,atom_ok⟩,⟨church_ok,pure_marker⟩,atom_ok⟩
  have b : Uses [] (projectFn ls) :=
    ⟨new_ok _,unary_ok,atom_ok,
      ⟨⟨uses_weaken (witness_pure _),unary_ok⟩,atom_ok⟩,
      ⟨new_ok _,unary_ok⟩,atom_ok⟩
  have c : Uses [] (.lam (factor r)) := ⟨new_ok _,factor_pure _ r⟩
  exact ⟨uses_weaken a,uses_weaken c,uses_weaken b,new_ok _⟩

theorem valid (i : Input) : One (B i) ∧ (B i).order = 6 ∧ Uses [] (lhs i) := by
  refine ⟨new_ok _,?_,Child.pack_pure _ ?_⟩
  · change max 3 (max 2 (mono (X (alphabet i))).order) = 6
    rw [Scan.degree,order_x _ (by simp [alphabet])]
    rfl
  · intro s m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
      exact pure_add _ q
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
      exact pure_line _ r

theorem pure (i : Input) (k : Solution i) : PureSolution (equation i) := by
  obtain ⟨ids,ne,d⟩ := k
  let b := (HOM.PCP.witnessModel i ids ne d).val
  let v := model (alphabet i) mem_alphabet b
  refine ⟨push (witness v) empty,?_,?_⟩
  · apply (Child.pack_iff _ _).mpr
    intro s m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨q,e,rfl⟩ := List.mem_map.mp h
      exact extra_front _ v (check_model _ _ _) q e (pass_model _ _ b q e)
    · obtain ⟨r,e,rfl⟩ := List.mem_map.mp h
      refine line_front _ _ v ?_
      have a := HOM.PCP.witness_solves i ids ne d r e
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp e
      exact (model_test _ _ b q).mpr a
  · intro _ j
    cases j with
    | vz => exact witness_pure _
    | vs j => cases j

theorem correct (i : Input) : Solution i ↔ Solvable (equation i) := by
  constructor
  · intro k
    obtain ⟨w,h,_⟩ := pure i k
    exact ⟨w,h⟩
  · rintro ⟨σ,h⟩
    change Conv (sub σ (lhs i)) J at h
    rw [← one_sub σ] at h
    exact HOM.PCP.matching_to_pcp i (source_back (alphabet i) (by simp [alphabet])
      (constraints i) (σ .vz) ((Child.pack_iff ..).mp h))

end Matching.Fixed.Functional.Branch
