import AdvBinary
import AdvTreeBits
import AdvMulti

/-! A direct diagonal with finite syntax. A program for the negative
instances would yield a controller accepting its own code precisely
when it does not accept that code. -/
namespace Matching.Adversary.Run

open Source
open Arena.Code (PureInput PureSolvable instanceOf)
variable {I : Type} {s : I → Tree} {c : I → Controller} {p : Prog}

theorem to_queue (p : Prog) :
    ∃ c : Controller, ∀ x, Accepts p x ↔ acceptsInput c x := by
  obtain ⟨q,h⟩ := tree_machine (.seq p .erase)
  obtain ⟨c,a⟩ := one_queue q
  refine ⟨c,fun x => Iff.trans ?_ (a (bits x))⟩
  rw [h]
  constructor
  · rintro ⟨v,b⟩
    refine ⟨.nil,⟨v,b,rfl⟩,?_⟩
    funext i
    simp [single,blank,set,bits]
  · rintro ⟨_,⟨v,b,_⟩,_⟩
    exact ⟨v,b⟩

theorem universal_matching (p : Prog) :
    ∃ F : Tree → Problem, Words id (fun x => output (F x)) ∧
      ∀ x, Restricted (F x) ∧ (Accepts p x ↔ Solvable (F x)) ∧
        (Accepts p x ↔ PureSolvable (F x)) := by
  obtain ⟨c,h⟩ := to_queue p
  refine ⟨instanceAt c,?_,fun x => ⟨restrictedAt c x,
    (h x).trans (accepts_iff c x),(h x).trans (pure_accepts_iff c x)⟩⟩
  exact outputProgram (q := instanceAt c)
    (buildsAt (c := fun _ => c) (Builds.const _ _) (Builds.input _))

theorem fixed_point (p : Prog) :
    ∃ c : Controller, Accepts p (Print.encode (selfInstance c)) ↔ Solvable (selfInstance c) := by
  obtain ⟨q,k⟩ := afterPrinter selfPrinter p
  obtain ⟨c,h⟩ := to_queue q
  exact ⟨c,(k c).symm.trans ((h _).trans (accepts_iff _ _))⟩

theorem diagonal (p : Prog) :
    ∃ P : Problem, Restricted P ∧
      (Accepts p (cells truth (output P)) ↔ Solvable P) ∧
      (PureSolvable P ↔ Solvable P) := by
  obtain ⟨q,k⟩ := afterPrinter prefixProgram p
  obtain ⟨c,h⟩ := fixed_point q
  refine ⟨selfInstance c,restrictedAt _ _,(k _).symm.trans h,?_⟩
  exact (pure_accepts_iff _ _).symm.trans (accepts_iff _ _)

theorem no_negation {Q : Prop} (h : ¬Q ↔ Q) : False :=
  let a : ¬Q := fun b => h.mpr b b
  a (h.mp a)

theorem no_reject (p : Prog) :
    ¬ ∀ P, Restricted P → (Accepts p (cells truth (output P)) ↔ ¬ Solvable P) := by
  obtain ⟨P,r,h,_⟩ := diagonal p
  exact fun a => no_negation ((a P r).symm.trans h)

theorem no_pure_reject (p : Prog) :
    ¬ ∀ P, Restricted P → (Accepts p (cells truth (output P)) ↔ ¬ PureSolvable P) := by
  obtain ⟨P,r,h,e⟩ := diagonal p
  exact fun a => no_negation ((a P r).symm.trans (h.trans e.symm))

theorem no_open_reject (p : Prog) :
    ¬ ∀ P, Restricted P → (Accepts p (cells truth (output P)) ↔ ¬ OpenSolvable P) := by
  obtain ⟨P,r,h,_⟩ := diagonal p
  exact fun a => no_negation ((a P r).symm.trans (h.trans (Matching.open_iff _).symm))

end Matching.Adversary.Run
