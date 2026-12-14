import AdvPrinter
import AdvBareWitness

/-! Given a controller and a tree, print the matching equation for the
controller on that tree. The tree can itself be the controller code. -/
namespace Matching.Adversary.Run

open Source
open Arena.Code (PureInput PureSolvable instanceOf)
variable {I : Type} {s : I → Tree} {c : I → Controller} {p : Prog}

def acceptsInput (c : Controller) (x : Tree) :=
  Queue.Runs c.machine c.machine.start (frame (bits x))

def instanceAt (c : Controller) (x : Tree) :=
  instanceOf (preload c (frame (bits x))).machine

def Restricted (P : Problem) : Prop :=
  PureInput P ∧ (∃ t, P.unknowns = [t] ∧ t.order = 8) ∧
    P.result = Arena.Code.Bundle Arena.Code.Target ∧ P.result.order = 7

theorem buildsAt {x : I → Tree} (a : Builds s (fun i => controllerCode (c i)))
    (h : Builds s x) :
    Builds s (fun i => Print.encode (instanceAt (c i) (x i))) :=
  Print.bInstance (c := fun i => preload (c i) (frame (bits (x i))))
    (build_preload s c _ a h.frame_bits)

theorem restrictedAt (c : Controller) (x : Tree) : Restricted (instanceAt c x) := by
  obtain ⟨a,b,d,e⟩ := Arena.Code.one_unknown (preload c (frame (bits x))).machine
  exact ⟨Arena.Code.pure_input _,⟨_,a,b⟩,d,e⟩

theorem accepts_iff (c : Controller) (x : Tree) :
    acceptsInput c x ↔ Solvable (instanceAt c x) :=
  (preload_iff _ _).symm.trans (Arena.Code.reduction _)

theorem pure_accepts_iff (c : Controller) (x : Tree) :
    acceptsInput c x ↔ PureSolvable (instanceAt c x) :=
  (preload_iff _ _).symm.trans (Arena.Code.pure_reduction _)

def selfInstance (c : Controller) := instanceAt c (controllerCode c)

theorem selfPrinter : Builds controllerCode (fun c => Print.encode (selfInstance c)) :=
  buildsAt (c := id) (Builds.input controllerCode) (Builds.input controllerCode)

def Accepts (p : Prog) (x : Tree) := ∃ t, Eval p x t

theorem afterPrinter {f : I → Tree} (a : Builds s f) (p : Prog) :
    ∃ q : Prog, ∀ i, Accepts q (s i) ↔ Accepts p (f i) := by
  obtain ⟨r,h⟩ := a
  refine ⟨.seq r p, fun i => ⟨?_,?_⟩⟩
  · rintro ⟨v,u,e,b⟩
    exact ⟨v,(h i).eq e ▸ b⟩
  · rintro ⟨v,b⟩
    exact ⟨v,f i,(h i).out,b⟩

end Matching.Adversary.Run
