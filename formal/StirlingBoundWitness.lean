import StirlingBoundTerms

/-!
Two positive equations in the sense of Definition 2.3. One closed long
answer must work in both applications. Conversion is Matching.Conv, whose
normal-form characterization is proved in Normal.lean.
-/
namespace Matching.StirlingBound
noncomputable section
open Classical

structure Experiment (I : Type) (A : Ty) where
  tests : Tests I
  table : Library I A
  probe : Library (I → Bool) (Probe A)
  lookup : ∀ (D : Nat → Type) (H : I → Bool) (i : I),
    probe.val D H (table.val D i) = chooseBit (H i)
  wrap : Bool

def orderSeven : Experiment SRow Z := ⟨seven,zs,gs,g_lookup,false⟩
def orderNine : Experiment URow U := ⟨nine,us,vs,v_lookup,true⟩

variable {I : Type} {Γ : Ctx} {A : Ty} {D : Nat → Type}

def goal (wrap b : Bool) : Tm Γ o :=
  let c : Tm Γ o := if b then .con 1 else .con 0
  if wrap then .app (.con 2) c else c

theorem goal_long (w b : Bool) : Long (goal (Γ := Γ) w b) := by
  cases w <;> cases b
  · exact .base (.con _)
  · exact .base (.con _)
  · exact .base (.app (.con _) (.base (.con _)))
  · exact .base (.app (.con _) (.base (.con _)))

def vacant : Assignment D [] := fun x => nomatch x

theorem goal_eval (C : Constants D) (e : Assignment D Γ) (w b : Bool) :
    eval C e (goal w b) = eval C vacant (goal w b) := by
  cases w <;> cases b <;> rfl

def test (p : Experiment I A) (leaf : (I → Bool) → Bool) : Tm [] (Y A) :=
  .lam (run p.tests.dom (fun i => branch (.app (.var .vz) (p.table.term i)))
    (fun f => goal p.wrap (leaf f)))

theorem test_long (p : Experiment I A) (leaf : (I → Bool) → Bool) : Long (test p leaf) :=
  .lam (long_tree _ _ (fun i => .app (.var _) (p.table.long i)) _ (fun _ => goal_long _ _))

theorem test_eval (p : Experiment I A) (leaf : (I → Bool) → Bool)
    (C : Constants D) (e : Assignment D []) (q : Val D (Probe A)) :
    eval C e (test p leaf) q =
    run p.tests.dom (fun i => q (p.table.val D i))
      (fun f => eval C vacant (goal p.wrap (leaf f))) := by
  simp only [test,eval,eval_tree,p.table.sound,extend,goal_eval C (extend q e)]

def witness (p : Experiment I A) (H : I → Bool) : Tm [] (X A) :=
  .lam (.app (.var .vz) (p.probe.term H))

theorem witness_long (p : Experiment I A) (H : I → Bool) : Long (witness p H) :=
  .lam (.base (.app (.var _) (p.probe.long H)))

theorem witness_eval (p : Experiment I A) (H : I → Bool) (leaf : (I → Bool) → Bool)
    (C : Constants D) (e : Assignment D []) :
    eval C e (.app (witness p H) (test p leaf)) = eval C e (goal p.wrap (leaf H)) := by
  simp only [witness,eval,extend,p.probe.sound]
  rw [test_eval]
  have h := funext (p.lookup D H)
  rw [h,lookup]
  exact (goal_eval C e _ _).symm

/-- Normalisation by evaluation gives *syntactic* conversion here.
    Equality in the two-element model alone would not suffice. -/
theorem witness_conv (p : Experiment I A) (H : I → Bool) (leaf : (I → Bool) → Bool) :
    Conv (.app (witness p H) (test p leaf)) (goal p.wrap (leaf H)) := by
  apply conv_iff.mpr
  unfold nf
  rw [witness_eval]

def Solution (p : Experiment I A) (H : I → Bool) (t : Tm [] (X A)) : Prop :=
  Long t ∧ Conv (.app t (test p star)) (goal p.wrap false) ∧
    Conv (.app t (test p (changed H))) (goal p.wrap true)

theorem solved (p : Experiment I A) (H : I → Bool) : Solution p H (witness p H) := by
  refine ⟨witness_long p H,witness_conv p H star,?_⟩
  have h := witness_conv p H (changed H)
  simpa only [changed,decide_true] using h

end
end Matching.StirlingBound
