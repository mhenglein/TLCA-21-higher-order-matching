import Saturation

namespace Matching

variable {Γ : Ctx} {a : Ty} {K : Sig} {M : Menu}

def allowedTree (M : Menu) : {Γ : Ctx} → {a : Ty} → Tm Γ a → Bool
  | Γ, a, .var _ => decide ((Γ,a) ∈ M)
  | Γ, a, .con _ => decide ((Γ,a) ∈ M)
  | Γ, a, .app f t => decide ((Γ,a) ∈ M) && (allowedTree M f && allowedTree M t)
  | Γ, a ⇒ b, .lam t => decide ((Γ,a ⇒ b) ∈ M) && allowedTree M t

theorem allowedTree_iff {t : Tm Γ a} : allowedTree M t = true ↔ Admitted M t := by
  induction t <;> simp_all only [allowedTree, Admitted, Bool.and_eq_true, decide_eq_true_eq]

def accepted (M : Menu) : {Γ : Ctx} → Sub Γ [] → Bool
  | [], _ => true
  | _ :: _, σ => allowedTree M (σ .vz) && accepted M (fun i => σ (.vs i))

theorem accepted_iff {σ : Sub Γ []} : accepted M σ = true ↔
    ∀ {b} (x : Var Γ b), Admitted M (σ x) := by
  induction Γ with
  | nil => exact ⟨(fun _ _ x => nomatch x),fun _ => rfl⟩
  | cons a Γ ih =>
    rw [accepted,Bool.and_eq_true,allowedTree_iff,ih]
    constructor
    · rintro ⟨h,g⟩ b x
      cases x with
      | vz => exact h
      | vs x => exact g x
    · exact fun h => ⟨h .vz,fun x => h (.vs x)⟩

def Available (K : Sig) (M : Menu) (σ : Sub Γ []) :=
  ∀ {a} (x : Var Γ a), Long (σ x) ∧ Uses K (σ x) ∧ Admitted M (σ x)

/-- The input restriction is on the open typing judgements that may arise
    inside witnesses. There is no size or application-depth limit here. -/
def AdmitsSolution (P : Problem) (M : Menu) := ∃ σ,
  Solves P σ ∧ Available P.alphabet M σ

theorem shrink (F : Frame) (σ : Sub Γ []) (h : Available K M σ) :
    ∃ τ : Sub Γ [], Good K (Saturation.cap F M) τ ∧
      (∀ {b} (x : Var Γ b), Admitted M (τ x)) ∧
      (∀ {b} (x : Var Γ b), F.denote (σ x) = F.denote (τ x)) := by
  induction Γ with
  | nil =>
    refine ⟨empty,?_,?_,?_⟩ <;> intro a x <;> cases x
  | cons a Γ ih =>
    obtain ⟨τ,g,m,e⟩ := ih (fun x => σ (.vs x)) (fun x => h (.vs x))
    obtain ⟨l,k,j⟩ := h .vz
    obtain ⟨u,d,p,q⟩ := Saturation.pump F _ l k j
    refine ⟨push u τ,?_,?_,?_⟩
    · intro b x
      cases x with
      | vz => exact d
      | vs x => exact g x
    · intro b x
      cases x with
      | vz => exact p
      | vs x => exact m x
    · intro b x
      cases x with
      | vz => exact congrFun q.symm F.env
      | vs x => exact e x

def solveIn (P : Problem) (M : Menu) : Bool :=
  let n := Saturation.cap (frame P.rhs) M
  (choices P.alphabet n P.unknowns).any fun σ =>
    accepted M σ && check (sub σ P.lhs) P.rhs

theorem solveIn_iff (P : Problem) (M : Menu) :
    solveIn P M = true ↔ AdmitsSolution P M := by
  simp only [solveIn, List.any_eq_true, Bool.and_eq_true, accepted_iff, check_iff]
  constructor
  · rintro ⟨σ,hm,g,e⟩
    refine ⟨σ,e,?_⟩
    intro b x
    obtain ⟨l,k,_⟩ := choices_iff.mp hm x
    exact ⟨l,k,g x⟩
  · rintro ⟨σ,p,h⟩
    obtain ⟨τ,g,m,e⟩ := shrink (frame P.rhs) σ h
    exact ⟨τ,choices_iff.mpr g,m,replace_values p e⟩

theorem solveIn_sound {P : Problem} {M : Menu} (h : solveIn P M = true) :
    Solvable P := by
  obtain ⟨σ,e,_⟩ := (solveIn_iff P M).mp h
  exact ⟨σ,e⟩

/-- Sufficient for unrestricted matching. The list is computed before the
    search and its coverage must be proved for every input. -/
def MenuCovers (menu : Problem → Menu) :=
  ∀ P, Solvable P → AdmitsSolution P (menu P)

theorem cover_of_menu (menu : Problem → Menu) (h : MenuCovers menu) :
    Covers (fun P => Saturation.cap (frame P.rhs) (menu P)) := by
  intro P p
  obtain ⟨σ,e,k⟩ := h P p
  obtain ⟨τ,g,_,z⟩ := shrink (frame P.rhs) σ k
  exact ⟨τ,replace_values e z,g⟩

end Matching
