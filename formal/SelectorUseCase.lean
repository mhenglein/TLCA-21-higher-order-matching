import SelectorUseLedger

namespace Matching.SelectorUse

open Profile (Mask Keeps full)
open Visit (size positive both_sizes)

/-- During a partially applied first call there are three
possibilities. It returns an already known result, selects a
later argument, or pays for a frozen environment. -/
inductive Flow (s : Seen Γ) (e : Env Γ Δ) :
    {a : Ty} → Track Γ a → Family Δ a → Prop
  | plain {a : Ty} {v : Family Δ a} (p : Safe 1 a v) : Flow s e .plain v
  | constant {a t : Ty} {v : Family Δ a} {x : Var Γ t} {f : Pick a → Pick t}
      (w : Family Δ (.atom a.result)) (q : Safe 1 _ w)
      (h : ∀ m, Conv (v m) (hold Δ a (w m))) :
      Flow s e (.start x f) v
  | select {a t : Ty} {v : Family Δ a} {x : Var Γ t} {f : Pick a → Pick t}
      (p : Pick a) (k : ∀ m, Conv (e m x) ((f p).term Δ))
      (h : ∀ m, Conv (v m) (p.term Δ)) :
      Flow s e (.start x f) v
  | paid {a t : Ty} {v : Family Δ a} {x : Var Γ t} {f : Pick a → Pick t}
      (L : List Nat) (d : Env Γ Δ) (w : Family Δ a)
      (ready : ∀ p, Ready (mark s x p) d)
      (agr : ∀ m, Keeps m L → ∀ {c} (y : Var Γ c), Conv (e m y) (d m y))
      (spare : Safe (L.length+1) a w)
      (h : ∀ m, Keeps m L → Conv (v m) (w m)) :
      Flow s e (.start x f) v

variable {Γ Δ : Ctx} {s : Seen Γ} {e : Env Γ Δ} {a b : Ty} {i : Nat}

theorem Flow.base {r : Track Γ (.atom i)} {v : Family Δ (.atom i)} (p : Flow s e r v) :
    Safe 1 (.atom i) v := by
  cases p with
  | plain h => exact h
  | constant w q h => exact q.change h
  | select j => cases j
  | paid L _ _ _ _ q h => exact q.pay L (Nat.le_refl _) h

end Matching.SelectorUse
