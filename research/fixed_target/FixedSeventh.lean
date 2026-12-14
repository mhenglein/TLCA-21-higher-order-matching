import FixedInterpolate

/-! The unknown occurs once in each left side, at the head,
with a single closed argument in the signature {a,c}. -/
namespace Matching.Fixed

open Scan (N O D P)
open HOM.PCP (Input Solution)
open Adversary.Trim (C one)
variable {Γ : Ctx} {S T : Ty}
open Scan (One)
open Adversary.Powers (numeral)
open HOM.Computability (Effective)
open HOM.Computability.Printing (Bits bitsCode emit application node emit_node eff_node eff_app)
open HOM.Computability.Alphabet (inputCode)
open Scan (ty term)
open MachineDiagonal (Program)

def interpolation (p : Input) : GroundPair := interpolate (Q p)

theorem uses_ren {Δ : Ctx} (K : Sig) (t : Tm Γ S) (ρ : Ren Γ Δ) :
    Uses K (ren ρ t) ↔ Uses K t := by
  induction t generalizing Δ with
  | var | con => rfl
  | app _ _ a b => exact and_congr (a _) (b _)
  | lam _ a => exact and_congr Iff.rfl (a _)

theorem uses_weaken {K : Sig} {t : Tm [] S} (h : Uses K t) :
    Uses K (sub (empty (Δ := Γ)) t) := by
  let ρ : Ren [] Γ := fun x => nomatch x
  have p := (uses_ren K t ρ).mpr h
  rw [← sub_id (ren ρ t),sub_ren,empty_unique (fun i => vars (ρ i)) empty] at p
  exact p

def Seventh (r : GroundPair) := r.ty.order = 7 ∧
  ∃ (s : Ty) (f g : Tm [] (s ⇒ O)), s.order = 5 ∧ One s ∧
    Uses [(O,0),(D,1)] f ∧ Uses [(O,0),(D,1)] g ∧
    r = ⟨Judge s,call f,call g,base,.app succ base⟩

theorem judge_order (h : S.order = 5) : (Judge S).order = 7 := by
  simp [Ty.order,h]

theorem seventh (p : Input) : Seventh (interpolation p) :=
  ⟨judge_order (new_order _),U p,low (Q p),high (Q p),new_order _,new_ok _,
   ⟨new_ok _,first_ok (by simp) p⟩,
   ⟨new_ok _,second_ok (by simp) p ⟨unary_ok,by simp⟩⟩,rfl⟩

theorem pure_supply (x : Tm [] S) (e : One S) (h : Uses [] x) :
    Uses [] (supply x) :=
  ⟨⟨e,atom_ok⟩,⟨e,atom_ok⟩,uses_weaken h⟩

def GroundPair.Pure (r : GroundPair) :=
  ∃ σ : Sub [r.ty] [], r.Fits σ ∧ ∀ {b} (i : Var [r.ty] b), Uses [] (σ i)

theorem interpolation_pure (p : Input) (h : Solution p) : (interpolation p).Pure := by
  obtain ⟨σ,a,b⟩ := (pure_reduction p).mp h
  have k := (is_one p σ).mp a
  let x : Tm [] (U p) := σ .vz
  have v : Conv (sub (push x empty) (Q p)) one := by
    erw [one_sub (S := U p) σ]
    exact k
  refine ⟨_,interpolate_takes (Q p) x v,?_⟩
  intro _ i
  cases i with
  | vz => exact pure_supply x (new_ok _) (b .vz)
  | vs i => cases i

theorem interpolation_reduction (p : Input) : Solution p ↔ (interpolation p).Solvable := by
  constructor
  · intro h
    obtain ⟨σ,v,_⟩ := interpolation_pure p h
    exact ⟨σ,v⟩
  · intro h
    obtain ⟨x,v⟩ := interpolate_gives _ h
    exact (reduction p).mpr ⟨push x empty,(is_one p _).mpr v⟩

theorem interpolation_open (p : Input) : Solution p ↔ (interpolation p).OpenSolvable :=
  (interpolation_reduction p).trans (GroundPair.open_iff _).symm

theorem interpolation_exact (p : Input) :
    Solution p ↔ ∃ z : Tm [] (Judge (U p)), Conv (.app z (low (Q p))) base ∧
      Conv (.app z (high (Q p))) (.app succ base) := by
  rw [interpolation_reduction]
  change (∃ σ : Sub [Judge (U p)] [], Conv (sub σ (call (low (Q p)))) base ∧
    Conv (sub σ (call (high (Q p)))) (.app succ base)) ↔ _
  simp only [call_run]
  exact ⟨fun ⟨σ,h⟩ => ⟨σ .vz,h⟩,fun ⟨z,h⟩ => ⟨push z empty,h⟩⟩

end Matching.Fixed
