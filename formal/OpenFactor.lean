import Fixing

/-! Exact universal test for reducing a factor problem to identity.
    The final unknown G is separate. All other unknowns may occur
    repeatedly in the argument t. Only t itself must avoid K. -/
namespace Matching.Parameter
open Relabel
variable {Γ : Ctx} {a b c : Ty} {i : Nat} {K : Sig}

theorem fixed {F : Image} (p : Fixes K F) {t : Tm Γ a} (m : Avoid K t) : map F t = t := by
  induction t with
  | var => rfl
  | @con Γ a n =>
    have e := p a n (fun k => m _ k List.mem_cons_self)
    rw [map,e]; rfl
  | app f u l r =>
    rw [map,l (fun k e q => m k e (List.mem_append_left _ q)),
      r (fun k e q => m k e (List.mem_append_right _ q))]
  | lam t ih => exact congrArg Tm.lam (ih m)

def AllInputs (K : Sig) (r : Tm [] (a ⇒ c)) :=
  ∀ (Γ : Ctx) (b : Ty) (t : Tm Γ (a ⇒ b)), Avoid K t →
    (Solvable (Factor.task t r) ↔ Solvable (Factor.task t (ident a [])))

theorem all_of_image {r : Tm [] (a ⇒ c)} {F : Image}
    (p : Fixes K F) (e : Solvable (Factor.decoder (map F r))) : AllInputs K r :=
  fun _ _ _ h => Factor.reduction (by rw [fixed p h]; exact .refl _) e

theorem contains {r : Tm [] (a ⇒ c)} (h : AllInputs K r) : Transfers K r :=
  fun b t => h [] b t

theorem open_iff (r : Tm [] (.atom i ⇒ c)) : AllInputs K r ↔ Transfers K r := by
  refine ⟨contains,fun e => ?_⟩
  obtain ⟨F,p,m⟩ := specialize_all K r ((criterion K r).mpr e)
  exact all_of_image p m

theorem exact_image (r : Tm [] (.atom i ⇒ c)) :
    AllInputs K r ↔ ∃ F : Image, Fixes K F ∧ Solvable (Factor.decoder (map F r)) :=
  ⟨fun h => specialize_all K r ((criterion K r).mpr (contains h)),
    fun ⟨_,p,e⟩ => all_of_image p e⟩

theorem test_iff (K : Sig) (r : Tm [] (.atom i ⇒ c)) :
    decideAll K r = true ↔ AllInputs K r :=
  (decision K r).trans (open_iff r).symm

def available (t : Tm Γ a) (r : Tm [] c) : Sig :=
  (symbols r).filter fun k => decide (k ∉ symbols t)

theorem avoids_available (t : Tm Γ a) (r : Tm [] c) : Avoid (available t r) t :=
  fun _ m => of_decide_eq_true (List.mem_filter.mp m).2

def accepts (t : Tm Γ (.atom i ⇒ b)) (r : Tm [] (.atom i ⇒ c)) :=
  decideAll (available t r) r

theorem match_iff {t : Tm Γ (.atom i ⇒ b)} {r : Tm [] (.atom i ⇒ c)}
    (p : accepts t r = true) :
    Factor.solve t = true ↔ Solvable (Factor.task t r) :=
  (Cellular.leaf_decision rfl).trans
    (((test_iff _ r).mp p) Γ b t (avoids_available t r)).symm

/-- Among subsets of the target signature omitted by this input,
    choosing all available keys loses no positive test. -/
theorem maximal {t : Tm Γ (.atom i ⇒ b)} {r : Tm [] (.atom i ⇒ c)}
    (s : K ⊆ symbols r) (m : Avoid K t) (p : decideAll K r = true) :
    accepts t r = true := by
  apply (test_iff _ _).mpr
  intro Δ d v h
  apply (test_iff _ _).mp p Δ d v
  exact fun k q => h k (List.mem_filter.mpr ⟨s q,decide_eq_true (m k q)⟩)

theorem direct_retract {r : Tm [] (.atom i ⇒ c)} (b : Ty)
    (h : decideAll K r = true) :
    Solvable (Factor.task (.var (.vz : Var [.atom i ⇒ b] (.atom i ⇒ b))) r) ↔
      Retract (.atom i) b := by
  obtain ⟨F,_,p⟩ := (exact_image _).mp ((test_iff K r).mp h)
  exact Factor.retract b F p

/-- The universal guard is sufficient on a particular pair. For
    closed input maps the inverse test has a short first-order path. -/
def answer? (t : Tm [] (.atom i ⇒ b)) (r : Tm [] (.atom i ⇒ c)) : Option Bool :=
  if accepts t r then some (Probe.inverse b t) else none

theorem verdict {t : Tm [] (.atom i ⇒ b)} {r : Tm [] (.atom i ⇒ c)} {d : Bool}
    (h : answer? t r = some d) : d = true ↔ Solvable (Factor.task t r) := by
  unfold answer? at h
  split at h
  · next p =>
    cases h
    exact (Probe.inverse_iff t).trans
      (((test_iff _ r).mp p) [] b t (avoids_available t r)).symm
  · cases h

end Matching.Parameter
