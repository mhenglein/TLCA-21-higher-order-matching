import Prefixes
import Universal
import Literal

/-! A fixed expression can stand for a fresh unknown in every
    one-variable context exactly when it has an open section.
    Matching a single fresh rigid constant already tests this. -/
namespace Matching.Sections
open Parameter

variable {Γ : Ctx} {a b : Ty} {m : Tm Γ a} {j : Nat}

def HasSection (m : Tm Γ a) :=
  ∃ σ : Sub Γ [a], Conv (sub σ m) (.var .vz)

def Onto (m : Tm Γ a) := ∀ t : Tm [] a, Solvable (Focus.problem m t)

def fill (m : Tm Γ a) (q : Tm [a] b) := sub (push m empty) q

def Universal (m : Tm Γ a) :=
  ∀ {b} (q : Tm [a] b) (t : Tm [] b),
    Solvable (Focus.problem (fill m q) t) ↔ Solvable (Focus.problem q t)

theorem rebuilt {σ : Sub Γ [a]} (p : Conv (sub σ m) (.var .vz)) (q : Tm [a] b) :
    Conv (sub σ (fill m q)) q := by
  rw [fill,sub_sub]
  apply Conv.trans _ (show Conv (sub vars q) q by rw [sub_id]; exact .refl _)
  apply sub_congr
  intro _ i
  cases i with
  | vz => exact p
  | vs j => cases j

theorem universal (h : HasSection m) : Universal m := by
  obtain ⟨σ,p⟩ := h
  intro b q t
  exact ⟨Exposure.transfer (σ := push m empty) (.refl _),Exposure.transfer (rebuilt p q)⟩

theorem all_values (h : Universal m) : Onto m := by
  intro t
  apply (h (.var .vz) t).mpr
  exact ⟨push t empty,.refl _⟩

/-- For one fresh constant, turn its use in every answer component
    into a reference to one and the same parameter. -/
def opened (a : Ty) (j : Nat) (σ : Sub Γ []) : Sub Γ [a] :=
  fun x => insert (a,j) .vz vac (σ x)

theorem opens (a : Ty) (j : Nat) (t : Tm [] b) :
    eval rigid (reflectVars (Γ := [a])) (insert (a,j) .vz vac t) =
    den (assign (a,j) (reflectVars (Γ := [a]) .vz)) t := by
  rw [interpret]
  apply congrArg (fun e : Assignment Tree [] => eval _ e t)
  funext _ x
  cases x

theorem section_of_fresh (f : (a,j) ∉ symbols m)
    (h : Solvable (Focus.problem m (.con j))) : HasSection m := by
  change ∃ σ : Sub Γ [], Conv (sub σ m) (.con j) at h
  obtain ⟨σ,e⟩ := h
  let v := reflectVars (Γ := [a]) .vz
  let C := assign (a,j) v
  have z := e.semantic C reflectVars
  change eval C reflectVars (sub σ m) = C a j at z
  erw [eval_sub] at z
  have env : (fun {b} (x : Var Γ b) => eval rigid reflectVars (opened a j σ x)) =
      (fun {b} (x : Var Γ b) => eval C reflectVars (σ x)) := by
    funext _ x
    exact opens a j _
  have q : eval rigid reflectVars (sub (opened a j σ) m) = v := by
    rw [eval_sub,env,← unchanged (a,j) v m f]
    exact z.trans (by simp [C,assign,Parameter.set])
  refine ⟨opened a j σ,conv_iff.mpr ?_⟩
  rw [nf,q]
  rfl

def fresh (m : Tm Γ a) := peak ((symbols m).map Prod.snd) + 1

theorem absent (m : Tm Γ a) : (a,fresh m) ∉ symbols m := by
  intro h
  have y : fresh m ≤ peak ((symbols m).map Prod.snd) :=
    le_peak (List.mem_map.mpr ⟨_,h,rfl⟩)
  exact Nat.not_succ_le_self _ y

theorem criterion (f : (a,j) ∉ symbols m) :
    Solvable (Focus.problem m (.con j)) ↔ Universal m :=
  ⟨fun s => universal (section_of_fresh f s),fun h => all_values h _⟩

theorem exact_section : HasSection m ↔ Universal m :=
  ⟨universal,fun h => section_of_fresh (absent m) (all_values h _)⟩

theorem exact_range : HasSection m ↔ Onto m :=
  ⟨fun s => all_values (universal s),fun h => section_of_fresh (absent m) (h _)⟩

theorem atomic (t : Tm Γ (.atom i)) :
    Focus.constantTest t (fresh t) = true ↔ Universal t :=
  (Focus.constant_iff _ _).trans (criterion (absent t))

end Matching.Sections
