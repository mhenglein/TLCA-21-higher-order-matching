import FixedTests

/-! Three more restrictions on targets and signatures. -/
namespace Matching.Fixed

open Scan (O D P N)
open Adversary.Trim (C one)
open Adversary.Powers (Counts Model black nil dark up observe recognize numeral)
variable {Γ Δ : Ctx} {S : Ty}
open HOM.PCP (Input reduce Solution)
open Scan (One)
open TypedSpines (arrows)

abbrev U (p : Input) := New (arrows (reduce p).parameters)
def Q (p : Input) : Tm [U p] C := product (reduce p).equations

def unary (p : Input) : Problem := ⟨[U p],D,single (Q p),succ⟩

structure GroundPair where
  ty : Ty
  left₀ : Tm [ty] O
  left₁ : Tm [ty] O
  right₀ : Tm [] O
  right₁ : Tm [] O

def GroundPair.Fits (r : GroundPair) {Γ : Ctx} (σ : Sub [r.ty] Γ) : Prop :=
  Conv (sub σ r.left₀) (sub empty r.right₀) ∧ Conv (sub σ r.left₁) (sub empty r.right₁)

def GroundPair.Solvable (r : GroundPair) := ∃ σ : Sub [r.ty] [], r.Fits σ
def GroundPair.OpenSolvable (r : GroundPair) := ∃ (Γ : Ctx) (σ : Sub [r.ty] Γ), r.Fits σ

theorem GroundPair.open_iff (r : GroundPair) : r.OpenSolvable ↔ r.Solvable := by
  constructor
  · rintro ⟨Γ,σ,a,b⟩
    let ρ : Sub Γ [] := fun _ => spare [] _
    have x := a.subst ρ
    have y := b.subst ρ
    have h := empty_unique (fun i => sub ρ (empty i)) empty
    rw [sub_sub,sub_sub,h] at x y
    exact ⟨_,x,y⟩
  · rintro ⟨σ,h⟩
    exact ⟨[],σ,h⟩

def two (p : Input) : GroundPair :=
  ⟨U p,first (Q p),second (Q p) succ,base,.app succ base⟩

def binary (p : Input) : Problem :=
  ⟨[U p],O,Scan.pair (first (Q p)) (second (Q p) branch),Scan.pair base (.app branch base)⟩

theorem is_one (p : Input) (σ : Sub [U p] []) :
    Solves (fixed p) σ ↔ Conv (sub σ (Q p)) one :=
  ⟨fun h => Conv.trans h identity_one,fun h => h.trans identity_one.symm⟩

theorem fits_unary (p : Input) (σ : Sub [U p] []) :
    Solves (unary p) σ ↔ Solves (fixed p) σ :=
  (unary_test (sub σ (Q p))).trans (is_one p σ).symm

theorem fits_two (p : Input) (σ : Sub [U p] []) :
    (two p).Fits σ ↔ Solves (fixed p) σ :=
  (ground_test (sub σ (Q p)) succ rfl).trans (is_one p σ).symm

theorem fits_binary (p : Input) (σ : Sub [U p] []) :
    Solves (binary p) σ ↔ Solves (fixed p) σ :=
  (binary_test (sub σ (Q p))).trans (is_one p σ).symm

theorem unary_reduction (p : Input) : Solution p ↔ Solvable (unary p) :=
  (reduction p).trans (exists_congr (fun σ => (fits_unary p σ).symm))

theorem two_reduction (p : Input) : Solution p ↔ (two p).Solvable :=
  (reduction p).trans (exists_congr (fun σ => (fits_two p σ).symm))

theorem binary_reduction (p : Input) : Solution p ↔ Solvable (binary p) :=
  (reduction p).trans (exists_congr (fun σ => (fits_binary p σ).symm))

theorem unary_open (p : Input) : Solution p ↔ OpenSolvable (unary p) :=
  (unary_reduction p).trans (Matching.open_iff _).symm

theorem two_open (p : Input) : Solution p ↔ (two p).OpenSolvable :=
  (two_reduction p).trans (GroundPair.open_iff _).symm

theorem binary_open (p : Input) : Solution p ↔ OpenSolvable (binary p) :=
  (binary_reduction p).trans (Matching.open_iff _).symm

theorem pure_unary (p : Input) : Solution p ↔ PureSolution (unary p) := by
  rw [pure_reduction]
  exact exists_congr (fun σ => and_congr (fits_unary p σ).symm Iff.rfl)

theorem pure_two (p : Input) : Solution p ↔ ∃ σ : Sub [(two p).ty] [],
    (two p).Fits σ ∧ ∀ {b} (i : Var [(two p).ty] b), Uses [] (σ i) := by
  rw [pure_reduction]
  exact exists_congr (fun σ => and_congr (fits_two p σ).symm Iff.rfl)

theorem pure_binary (p : Input) : Solution p ↔ PureSolution (binary p) := by
  rw [pure_reduction]
  exact exists_congr (fun σ => and_congr (fits_binary p σ).symm Iff.rfl)

end Matching.Fixed
