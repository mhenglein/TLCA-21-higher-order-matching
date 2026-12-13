import OpenFactor

/-! The head condition of Regnier and Urzyczyn, Lemma 3.3(2),
    and sufficiency for an atomic source in the environment convention. -/
namespace Matching.LastAtom
open Parameter Cellular
variable {a b c : Ty} {i : Nat}

theorem witnesses (a b : Ty) :
    Retract a b ↔ ∃ f : Tm [] (a ⇒ b), Solvable (Factor.decoder f) := by
  let v : Tm [a ⇒ b] (a ⇒ b) := .var .vz
  have e : retractProblem a b = Factor.task v (ident a []) := rfl
  rw [retract_iff,e,Factor.factor]
  constructor
  · rintro ⟨σ,g,h⟩
    exact ⟨σ .vz,(Factor.decoded _).mpr ⟨g,h⟩⟩
  · rintro ⟨f,p⟩
    obtain ⟨g,h⟩ := (Factor.decoded _).mp p
    exact ⟨push f empty,g,h⟩

theorem trans (ab : Retract a b) (bc : Retract b c) : Retract a c := by
  obtain ⟨f,u⟩ := (witnesses _ _).mp ab
  obtain ⟨v,p⟩ := (witnesses _ _).mp bc
  obtain ⟨g,h⟩ := (Factor.decoded _).mp u
  obtain ⟨w,q⟩ := (Factor.decoded _).mp p
  have l : den rigid (Factor.comp g f) = den rigid (ident a []) := h.semantic _ _
  have r : den rigid (Factor.comp w v) = den rigid (ident b []) := q.semantic _ _
  apply (witnesses _ _).mpr
  refine ⟨Factor.comp v f,(Factor.decoded _).mpr ⟨Factor.comp g w,sufficient ?_⟩⟩
  funext x
  have z := congrFun r (den rigid f x)
  rw [evaluates] at z
  change _ = den rigid f x at z
  rw [evaluates,evaluates,evaluates,z,← evaluates,l]

theorem into (b : Ty) : Retract (.atom b.result) b := by
  induction b with
  | atom _ => exact self _
  | arr a b _ h => exact trans h (projection b a)

theorem atomic (i : Nat) (b : Ty) : Retract (.atom i) b ↔ b.result = i := by
  constructor
  · intro h
    obtain ⟨f,p⟩ := (witnesses _ _).mp h
    exact Classical.byContradiction fun n => Switch.needed p (ignored n)
  · intro e
    subst i
    exact into b

theorem same (h : Retract a b) : a.result = b.result :=
  ((atomic _ b).mp (trans (into a) h)).symm

theorem exact_factor {r : Tm [] (.atom i ⇒ c)} {K : Sig}
    (p : decideAll K r = true) (b : Ty) :
    Solvable (Factor.task (.var (.vz : Var [.atom i ⇒ b] (.atom i ⇒ b))) r) ↔
      b.result = i :=
  (direct_retract b p).trans (atomic i b)

end Matching.LastAtom
