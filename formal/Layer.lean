import Prune

namespace Matching.Visibility

def closedRoles : Roles [] := fun x => nomatch x
def closedEnv : Envs [] := fun _ => reflectVars

def layer {a : Ty} (t : Tm [] a) (p : Mode) := (prune p closedRoles false 0 t).1

def atLayer {Γ : Ctx} (σ : Sub Γ []) (p : Mode) : Sub Γ [] :=
  fun x => layer (σ x) p

theorem layer_safe {a : Ty} {t : Tm [] a} (l : Long t) :
    Safe a (fun p => eval rigid reflectVars (layer t p)) := by
  exact (prune_safe t closedRoles false 0 closedEnv (by intro _ x; cases x)).1 l

theorem substitution_control (P : Problem) (σ : Candidate P)
    (l : ∀ {a} (x : Var P.unknowns a), Long (σ x)) :
    ∃ bad : List Nat, bad.length ≤ heads (nf (sub σ P.lhs)) ∧
      ∀ k, k ∉ bad → nf (sub (atLayer σ (some k)) P.lhs) = nf (sub σ P.lhs) := by
  let e : Envs P.unknowns := fun p {_} i => eval rigid reflectVars (layer (σ i) p)
  have ok : ∀ {b} (x : Var P.unknowns b), Safe b (fun p => e p x) :=
    fun x => layer_safe (l x)
  have h := (safe_reads_bare _).1 _ (safe_term P.lhs e ok)
  have eq (p : Mode) :
      (bridge P.result).down (Interpreted P.lhs e p) 0 =
        nf (sub (atLayer σ p) P.lhs) := by
    rw [nf,eval_sub]; rfl
  have orig : @atLayer _ σ none = @σ := by
    funext _ i
    exact congrArg Prod.fst (intact (σ i) closedRoles false 0)
  obtain ⟨bad,d,w⟩ := h 0
  dsimp only at d w
  rw [eq,orig] at d
  refine ⟨bad,d,?_⟩
  intro k hk
  have z := w k hk
  rw [eq,eq,orig] at z
  exact z

/-- Across all unknowns at once, some rigid layer at or before the number
    of heads of the normal goal can be replaced by ground spares. -/
theorem layer_solution {P : Problem} {σ : Candidate P} (s : Solves P σ)
    (l : ∀ {a} (x : Var P.unknowns a), Long (σ x)) :
    ∃ k ≤ heads (nf P.rhs), Solves P (atLayer σ (some k)) := by
  obtain ⟨bad,d,w⟩ := substitution_control P σ l
  have e := Conv.same_nf s
  rw [e] at d
  obtain ⟨k,le,fresh⟩ := missing bad d
  exact ⟨k,le,conv_iff.mpr ((w k fresh).trans e)⟩

end Matching.Visibility
