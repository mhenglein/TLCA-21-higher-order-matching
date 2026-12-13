import Unwrap

/-! A finite menu for every component seen in the left term. It
    applies to every solution, with no minimality or type order premise. -/
namespace Matching.Exposure

variable {Γ Δ : Ctx} {a b : Ty} {P : Problem} {σ : Candidate P}

def visible (P : Problem) :=
  seen P.unknowns.length P.lhs ++ seen P.unknowns.length (shorten (normal P.lhs))

theorem forced (i : Var P.unknowns a) (s : Solves P σ) (h : i.level ∈ visible P) :
    Fits (σ i) (body P.rhs) (symbols (normal P.rhs)) := by
  have go (v : Tm P.unknowns P.result) (e : Conv (sub σ v) P.rhs)
      (m : i.level ∈ seen P.unknowns.length v) :
      Fits (σ i) (body P.rhs) (symbols (normal P.rhs)) := by
    have r : Rigid P.unknowns.length σ := fun x l => False.elim (Nat.not_le_of_lt x.lt l)
    have u := (scan v i r m).2
    simp only [body,same e] at u
    exact u
  rcases List.mem_append.mp h with p | p
  · exact go _ s p
  · have e := (correct P.lhs).1.trans (shortening _)
    exact go _ ((e.symm.subst σ).trans s) p

def needed : Ty × Nat → Bool
  | (.atom _,0) => false
  | _ => true

def alphabet (r : Tm [] b) := ((symbols (normal r)).filter needed).eraseDups

theorem uses {t : Tm Γ a} {r : Tm [] b} (m : symbols t ⊆ symbols (normal r)) :
    Uses (alphabet r) t := by
  induction t with
  | var => trivial
  | @con Γ a j =>
    by_cases h : needed (a,j) = true
    · exact Or.inl (List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨m List.mem_cons_self,h⟩))
    · cases a <;> cases j <;> simp_all [needed,Uses,Allowed]
  | app f x u v => exact ⟨u (fun _ w => m (List.mem_append_left _ w)),
      v (fun _ w => m (List.mem_append_right _ w))⟩
  | lam _ u => exact u m

def menu (r : Tm [] b) (a : Ty) := gen (alphabet r) (body r + a.arity) [] a

theorem listed (i : Var P.unknowns a) (s : Solves P σ) (h : i.level ∈ visible P) :
    normal (σ i) ∈ menu P.rhs a := by
  obtain ⟨d,k⟩ := forced i s h
  apply gen_complete (correct _).2 (uses k)
  unfold body at *
  omega

structure Batch (Γ : Ctx) where
  rest : Ctx
  choices : List (Sub Γ rest)

def assign (p : Batch Γ) (l : List (Tm [] a)) : Batch (a :: Γ) :=
  ⟨p.rest, l.flatMap fun x => p.choices.map fun τ => @push _ _ _ (sub empty x) τ⟩

def keep (p : Batch Γ) (a : Ty) : Batch (a :: Γ) :=
  ⟨a :: p.rest,p.choices.map fun τ => @slift _ _ a τ⟩

def batch (l : List Nat) (r : Tm [] b) : (Γ : Ctx) → Batch Γ
  | [] => ⟨[],[empty]⟩
  | a :: Γ =>
    let t := batch l r Γ
    if Γ.length ∈ l then assign t (menu r a) else keep t a

def Represents (p : Batch Γ) (σ : Sub Γ []) :=
  ∃ τ ∈ p.choices, ∃ ρ : Sub p.rest [], ∀ {c} (i : Var Γ c), Conv (σ i) (sub ρ (τ i))

theorem assigned {p : Batch Γ} {σ : Sub (a :: Γ) []} {l : List (Tm [] a)}
    (h : Represents p (fun i => σ (.vs i))) (m : normal (σ .vz) ∈ l) :
    Represents (assign p l) σ := by
  obtain ⟨τ,g,ρ,e⟩ := h
  refine ⟨push (sub empty (normal (σ .vz))) τ,
    List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨_,g,rfl⟩⟩,ρ,?_⟩
  intro _ i
  cases i with
  | vz =>
    change Conv _ (sub ρ (sub empty (normal (σ .vz))))
    rw [Focus.sub_closed]
    exact (correct _).1
  | vs j => exact e j

theorem kept {p : Batch Γ} {σ : Sub (a :: Γ) []}
    (h : Represents p (fun i => σ (.vs i))) : Represents (keep p a) σ := by
  obtain ⟨τ,g,ρ,e⟩ := h
  refine ⟨slift τ,List.mem_map.mpr ⟨_,g,rfl⟩,push (σ .vz) ρ,?_⟩
  intro _ i
  cases i with
  | vz => exact .refl _
  | vs j =>
    change Conv _ (sub (push (σ .vz) ρ) (ren shift (τ j)))
    rw [sub_ren]
    exact e j

theorem project (l : List Nat) (r : Tm [] b) (σ : Sub Γ [])
    (h : ∀ {a} (i : Var Γ a), i.level ∈ l → normal (σ i) ∈ menu r a) :
    Represents (batch l r Γ) σ := by
  induction Γ with
  | nil => exact ⟨empty,List.mem_cons_self,empty,fun i => nomatch i⟩
  | cons a Γ ih =>
    have p := ih (fun i => σ (.vs i)) (fun i m => h (.vs i) m)
    rw [batch]
    split
    · next q => exact assigned p (h .vz q)
    · exact kept p

def splitAll (P : Problem) := batch (visible P) P.rhs P.unknowns

theorem every (s : Solves P σ) : Represents (splitAll P) σ :=
  project _ _ _ fun i => listed i s

end Matching.Exposure
