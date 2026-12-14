import AdvUndecidable

/-! Any exact binary printer from controllers inherits the diagonal.
    Separate the input promise from the interpretation of the output. -/
namespace Matching.Adversary.Run

open Source
open Tape (Machine Stops DecidesAt simulate rejects_iff)
variable {X : Type} {s : X → Tree} {code : X → Bits} {yes good : X → Prop}

structure Compiler (code : X → Bits) (good yes : X → Prop) where
  build : Controller → X
  printer : Words controllerCode (fun c => code (build c))
  promise : ∀ c, good (build c)
  correct : ∀ c, Queue.acceptsQueue c.machine ↔ yes (build c)

variable (a : Compiler code good yes)
include a

theorem Compiler.reduction (M : Machine) :
    ∃ F : Bits → X, Words (cells truth) (fun x => code (F x)) ∧
      ∀ x, good (F x) ∧ (Stops M x true ↔ yes (F x)) := by
  obtain ⟨p,h⟩ := simulate M true
  obtain ⟨c,q⟩ := to_queue p
  let input := fun w : Bits => preload c (frame (bits (cells truth w)))
  have v : Builds (cells truth) (fun w => controllerCode (input w)) :=
    build_preload _ (fun _ => c) _ (Builds.const _ _) (Builds.input _).frame_bits
  refine ⟨fun w => a.build (input w),a.printer.along input v,fun w => ⟨a.promise _,?_⟩⟩
  exact (h w).symm.trans ((q _).trans
    ((preload_iff c _).symm.trans (a.correct (input w))))

theorem Compiler.self (M : Machine) (b : Bool) :
    ∃ z, good z ∧ (Stops M (code z) b ↔ yes z) := by
  obtain ⟨p,h⟩ := simulate M b
  let loaded := fun c => preload c (frame (bits (controllerCode c)))
  have v : Builds controllerCode (fun c => controllerCode (loaded c)) :=
    build_preload _ id _ (Builds.input _) (Builds.input _).frame_bits
  obtain ⟨q,k⟩ := afterPrinter (a.printer.along loaded v) p
  obtain ⟨c,u⟩ := to_queue q
  exact ⟨a.build (loaded c),a.promise _,
    (h _).symm.trans ((k c).symm.trans ((u _).trans
      ((preload_iff c _).symm.trans (a.correct _))))⟩

theorem Compiler.undecidable (M : Machine) :
    ¬ ∀ z, good z → DecidesAt M (code z) (yes z) := by
  obtain ⟨z,r,h⟩ := a.self M false
  exact fun v => no_negation ((rejects_iff (v z r)).symm.trans h)

theorem Compiler.negative_unrecognizable (M : Machine) :
    ¬ ∀ z, good z → (Stops M (code z) true ↔ ¬ yes z) := by
  obtain ⟨z,r,h⟩ := a.self M true
  exact fun v => no_negation ((v z r).symm.trans h)

end Matching.Adversary.Run
