import ExposureExamples

/-! Finitely many candidates after dropping the common prefix do
    not imply finitely many original long answers. -/
namespace Matching.Exposure
open Examples Counting Demand.BoundTarget

variable {Γ : Ctx}

def loop : {Γ : Ctx} → Var Γ H → Var Γ A → Nat → Tm Γ A
  | _, _, z, 0 => .var z
  | _, h, z, n+1 => .app (.var h) (.lam (loop (.vs h) (.vs z) n))

def large (n : Nat) : Tm [] T :=
  .lam (.lam (Middle.fork (.con 0)
    (Middle.fork (loop (.vs .vz) .vz n) (.con 0))))

theorem loop_form (h : Var Γ H) (z : Var Γ A) (n : Nat) :
    Long (loop h z n) ∧ depth (loop h z n) = 2*n+1 := by
  induction n generalizing Γ with
  | zero => exact ⟨.base (.var _),rfl⟩
  | succ n ih =>
    obtain ⟨l,e⟩ := ih (.vs h) (.vs z)
    refine ⟨.base (.app (.var _) (.lam l)),?_⟩
    simp only [loop,depth,e]
    omega

def root : Obj H := eval rigid reflectVars (Demand.Reentry.back (Γ := []))

theorem loops (h : Var Γ H) (z : Var Γ A) (n : Nat) (e : Assignment Tree Γ)
    (p : e h = root) : eval rigid e (loop h z n) = e z := by
  induction n generalizing Γ with
  | zero => rfl
  | succ n ih =>
    rw [loop,eval,eval,p]
    exact ih (.vs h) (.vs z) (extend (a := D) _ e) p

theorem long_fork {x y : Tm Γ A} (p : Long x) (q : Long y) : Long (Middle.fork x y) :=
  .base (.app (.app (.con _) p) q)

theorem unbounded (n : Nat) :
    Long (large n) ∧ body (large n) = 2*n+3 ∧
    Solves Middle.positive (push (large n) empty) := by
  obtain ⟨l,e⟩ := loop_form (.vs .vz : Var [A,H] H) .vz n
  have p : Long (large n) :=
    .lam (.lam (long_fork (.base (.con _)) (long_fork l (.base (.con _)))))
  refine ⟨p,?_,conv_iff.mpr ?_⟩
  · rw [body,fixed p]
    simp only [large,T,D,H,A,Middle.fork,depth,Ty.arity,e]
    omega
  · have q : eval rigid reflectVars (sub (push (large n) empty) Middle.positive.lhs) =
        eval rigid reflectVars Middle.target := by
      funext x
      change eval rigid (extend x (extend root reflectVars))
        (Middle.fork (.con 0) (Middle.fork (loop (.vs .vz) .vz n) (.con 0))) = _
      simp only [Middle.fork,eval]
      rw [loops _ _ _ _ rfl]
      rfl
    erw [nf,nf,q]; rfl

theorem separate {m n : Nat} (p : Conv (large m) (large n)) : m = n := by
  have e : body (large m) = body (large n) := by simp only [body,same p]
  rw [(unbounded m).2.1,(unbounded n).2.1] at e
  omega

end Matching.Exposure
