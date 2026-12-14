import SelectorUseCase

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

def given (e : Env Γ Δ) (t : Family Γ a) : Family Δ a := fun m => sub (e m) (t m)

def Fits (s : Seen Γ) (t : Family Γ a) :=
  ∀ {Δ} (e : Env Γ Δ), Ready s e → Safe 1 a (given e t)

variable {Γ Δ : Ctx} {a b : Ty} {s : Seen Γ} {e : Env Γ Δ}
  {r : Track Γ (a ⇒ b)} {v : Family Δ (a ⇒ b)} {t : Family Γ a}

theorem Flow.more (p : Flow s e r v) (g : Ready s e) (u : Fits (within s r) t) :
    Flow s e (next r) (fun m => .app (v m) (given e t m)) := by
  cases p with
  | plain p => exact .plain (Safe.app p (u _ g))
  | constant w q h =>
    exact .constant w q fun m => ((h m).app (.refl _)).trans (hold_app _ _)
  | @select _ _ x f p k h =>
    cases p with
    | here =>
      have m : Ready (within s (.start x f)) e := by
        have a : head (.atom b.result) b = some .here := by simp [head]
        simp only [within,a,Option.map_some]
        exact g.matched (p := some (f .here)) k
      exact .constant _ (u _ m) (fun j => ((h j).app (.refl _)).trans (here_app _))
    | there p =>
      exact .select p k (fun j => ((h j).app (.refl _)).trans (there_app _ _))
  | paid L d w ready z q h =>
    exact .paid L d (fun m => .app (w m) (given d t m)) ready z
      (Safe.app q (u _ (ready _))) (fun m b => (h m b).app (sub_congr _ _ _ (z m b)))

end Matching.SelectorUse
