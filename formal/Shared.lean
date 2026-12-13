import Sections

/-! One operation U called twice with different arguments. The
    intermediate type d and the domain of the ultimate test are arbitrary. -/
namespace Matching.Shared

open Sections
abbrev A (i : Nat) := Ty.atom i
abbrev Endo (i : Nat) := A i ⇒ A i
abbrev H (d : Ty) (i : Nat) := (d ⇒ A i) ⇒ A i
abbrev Op (d : Ty) (i : Nat) := H d i ⇒ Endo i

variable {d b c : Ty} {i : Nat} {g : Tm [] (H d i)} {r : Tm [] (A i)}

def read (g : Tm [] (H d i)) : Tm [] (Endo i) :=
  .lam (.app (ren shift g) (.lam (.var (.vs .vz))))

def passes (g : Tm [] (H d i)) := check (read g) (ident (A i) [])

/-- λx. U g (U (λ_.x) r). -/
def twice (g : Tm [] (H d i)) (r : Tm [] (A i)) : Tm [Op d i] (Endo i) :=
  .lam (.app (.app (.var (.vs .vz)) (sub empty g))
    (.app (.app (.var (.vs .vz)) (.lam (.var (.vs .vz)))) (sub empty r)))

/-- λh y. h (λ_.F y), using a single new F. -/
def realize (d : Ty) (i : Nat) : Tm [Endo i] (Op d i) :=
  .lam (.lam (.app (.var (.vs .vz))
    (.lam (.app (.var (.vs (.vs (.vs .vz)))) (.var (.vs .vz))))))

theorem weaken {D : Nat → Type} (C : Constants D) {Γ : Ctx} (e : Assignment D Γ)
    (v : Tm [] b) (a : Assignment D []) : eval C e (sub empty v) = eval C a v := by
  rw [eval_sub]
  apply congrArg (fun f : Assignment D [] => eval C f v)
  funext _ j
  cases j

theorem reading {D : Nat → Type} (C : Constants D) (e : Assignment D [])
    (g : Tm [] (H d i)) (x : D i) : eval C e (read g) x = eval C e g (fun _ => x) := by
  simp only [read,eval,eval_ren,extend,shift]
  rfl

theorem builds (e : passes g = true) (r : Tm [] (A i)) :
    HasSection (twice g r) := by
  have id := (check_iff.mp e).semantic rigid reflectVars
  refine ⟨push (realize d i) empty,conv_iff.mpr ?_⟩
  have q : eval rigid reflectVars (sub (push (realize d i) empty) (twice g r)) =
      eval rigid reflectVars (.var (.vz : Var [Endo i] (Endo i))) := by
    funext x
    rw [eval_sub]
    simp only [twice,eval,extend,push,realize]
    rw [weaken _ _ g reflectVars]
    exact (reading rigid reflectVars g (reflectVars (Γ := [Endo i]) .vz x)).symm.trans
      (congrFun id _)
  rw [nf,nf,q]

def task (g : Tm [] (H d i)) (r : Tm [] (A i)) (x : Tm [] (b ⇒ A i))
    (t : Tm [] (b ⇒ A i)) :=
  Focus.problem (fill (twice g r) (Factor.task x t).lhs) t

theorem through (h : passes g = true) (r : Tm [] (A i))
    (x t : Tm [] (b ⇒ A i)) :
    Solvable (task g r x t) ↔ Solvable (Factor.task x t) :=
  universal (builds h r) _ _

theorem factor_ready (x : Tm [] (b ⇒ A i)) (t : Tm [] (b ⇒ c)) :
    Exposure.ready (Factor.task x t) = true := by
  apply Exposure.ready_iff.mpr
  intro a j m
  cases j with
  | vz =>
    apply False.elim
    apply m
    apply List.mem_append_left
    simp [Exposure.seen,Factor.task,Factor.comp,Exposure.solid,Exposure.inert,A,Ty.result,Var.level,
      ren,shift]
  | vs j => cases j

theorem solve_factor (x : Tm [] (b ⇒ A i)) (t : Tm [] (b ⇒ c)) :
    Exposure.solve (Factor.task x t) = true ↔ Solvable (Factor.task x t) :=
  Exposure.decide_ready (factor_ready x t)

theorem decision (h : passes g = true) (r : Tm [] (A i))
    (x t : Tm [] (b ⇒ A i)) :
    Exposure.solve (Factor.task x t) = true ↔ Solvable (task g r x t) :=
  (solve_factor x t).trans (through h r x t).symm

end Matching.Shared
