import Support

namespace Matching

/-- All declarations in the left context are simultaneous unknowns.
    The right term is closed. The shared result type may be an arrow. -/
structure Problem where
  unknowns : Ctx
  result : Ty
  lhs : Tm unknowns result
  rhs : Tm [] result

abbrev Candidate (P : Problem) := Sub P.unknowns []

def Solves (P : Problem) (σ : Candidate P) := Conv (sub σ P.lhs) P.rhs
def Solvable (P : Problem) := ∃ σ, Solves P σ
def OpenSolvable (P : Problem) :=
  ∃ (Γ : Ctx) (σ : Sub P.unknowns Γ), Conv (sub σ P.lhs) (sub empty P.rhs)

theorem empty_unique {Γ : Ctx} (σ τ : Sub [] Γ) : @σ = @τ := by
  funext _ x
  cases x

/-- No closure condition on the solution was needed in Definition 2.2.
    Here it is harmless because every base type has a spare. -/
theorem open_iff (P : Problem) : OpenSolvable P ↔ Solvable P := by
  constructor
  · rintro ⟨Γ,σ,e⟩
    let close : Sub Γ [] := fun {a} _ => spare [] a
    have p := e.subst close
    rw [sub_sub, sub_sub] at p
    have h := empty_unique (fun x => sub close (empty x)) vars
    rw [h,sub_id] at p
    exact ⟨_,p⟩
  · rintro ⟨σ,e⟩
    refine ⟨[],σ,?_⟩
    rw [empty_unique empty vars, sub_id]
    exact e

def Problem.alphabet (P : Problem) := symbols P.lhs ++ symbols P.rhs

def Good (K : Sig) (n : Nat) {Γ : Ctx} (σ : Sub Γ []) :=
  ∀ {a} (x : Var Γ a), Bounded K n (σ x)

def Within (P : Problem) (n : Nat) :=
  ∃ σ, Solves P σ ∧ Good P.alphabet n σ

def choices (K : Sig) (n : Nat) : (Γ : Ctx) → List (Sub Γ [])
  | [] => [empty]
  | a :: Γ => (gen K n [] a).flatMap fun t =>
      (choices K n Γ).map fun σ => push t σ

theorem choices_iff {Γ : Ctx} {K : Sig} {n : Nat} {σ : Sub Γ []} :
    @σ ∈ choices K n Γ ↔ Good K n σ := by
  induction Γ with
  | nil =>
    constructor
    · intro _ a x; cases x
    · intro _; exact List.mem_singleton.mpr (empty_unique σ empty)
  | cons a Γ ih =>
    rw [choices,List.mem_flatMap]
    constructor
    · rintro ⟨t,ht,h⟩
      obtain ⟨τ,hm,rfl⟩ := List.mem_map.mp h
      intro b x
      cases x with
      | vz => exact gen_sound ht
      | vs x => exact (ih.mp hm) x
    · intro h
      refine ⟨σ .vz,gen_iff.mpr (h .vz),List.mem_map.mpr
        ⟨(fun {_} x => σ (.vs x)),ih.mpr (fun x => h (.vs x)),?_⟩⟩
      funext _ x
      cases x <;> rfl

/-- A single finite stage. A false answer excludes only this stage. -/
def search (P : Problem) (n : Nat) : Bool :=
  (choices P.alphabet n P.unknowns).any (fun σ => check (sub σ P.lhs) P.rhs)

theorem search_iff {P : Problem} {n : Nat} : search P n = true ↔ Within P n := by
  rw [search,List.any_eq_true]
  constructor
  · rintro ⟨σ,hm,h⟩
    exact ⟨σ,check_iff.mp h,choices_iff.mp hm⟩
  · rintro ⟨σ,h,good⟩
    exact ⟨σ,choices_iff.mpr good,check_iff.mpr h⟩

theorem search_sound {P : Problem} {n : Nat} (h : search P n = true) :
    Solvable P := by
  obtain ⟨σ,e,_⟩ := search_iff.mp h
  exact ⟨σ,e⟩

theorem Good.mono {K : Sig} {n m : Nat} {Γ : Ctx} {σ : Sub Γ []}
    (h : Good K n σ) (le : n ≤ m) : Good K m σ := by
  intro a x
  obtain ⟨l,g,d⟩ := h x
  exact ⟨l,g,Nat.le_trans d le⟩

theorem search_mono {P : Problem} {n m : Nat} (h : search P n = true) (le : n ≤ m) :
    search P m = true := by
  obtain ⟨σ,e,g⟩ := search_iff.mp h
  exact search_iff.mpr ⟨σ,e,Good.mono g le⟩

theorem compact_sub (K : Sig) {Γ : Ctx} (σ : Sub Γ []) :
    ∃ (n : Nat) (τ : Sub Γ []), Good K n τ ∧
      ∀ {a} (x : Var Γ a), Conv (trim K (σ x)) (τ x) := by
  induction Γ with
  | nil =>
    refine ⟨0,empty,?_,?_⟩ <;> intro a x <;> cases x
  | cons a Γ ih =>
    obtain ⟨n,τ,g,e⟩ := ih (fun x => σ (.vs x))
    obtain ⟨u,p,l,k⟩ := small_alphabet K (σ .vz)
    refine ⟨max (depth u) n, push u τ, ?_, ?_⟩
    · intro b x
      cases x with
      | vz => exact ⟨l,k,Nat.le_max_left _ _⟩
      | vs i => exact Good.mono g (Nat.le_max_right _ _) i
    · intro b x
      cases x with
      | vz => exact p
      | vs i => exact e i

theorem eventually (P : Problem) : Solvable P ↔ ∃ n, search P n = true := by
  constructor
  · rintro ⟨σ,e⟩
    have p := Conv.trimmed e P.alphabet
    have vl : symbols P.lhs ⊆ P.alphabet := fun _ h => List.mem_append_left _ h
    have vr : symbols P.rhs ⊆ P.alphabet := fun _ h => List.mem_append_right _ h
    rw [trim_sub,trim_fix vl,trim_fix vr] at p
    obtain ⟨n,τ,g,q⟩ := compact_sub P.alphabet σ
    have z := sub_congr P.lhs (fun x => trim P.alphabet (σ x)) τ q
    exact ⟨n,search_iff.mpr ⟨τ,z.symm.trans p,g⟩⟩
  · rintro ⟨n,h⟩; exact search_sound h

/-- The additional obligation for any proposed terminating depth bound.
    No existence of such a bound is assumed by the preceding results. -/
def Covers (bound : Problem → Nat) :=
  ∀ P, Solvable P → Within P (bound P)

theorem decide_of_cover (bound : Problem → Nat) (proof : Covers bound) (P : Problem) :
    search P (bound P) = true ↔ Solvable P :=
  ⟨search_sound,fun h => search_iff.mpr (proof P h)⟩

end Matching
