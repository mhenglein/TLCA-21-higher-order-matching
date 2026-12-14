import RepeatHeadTwinLambda

namespace Matching.RepeatHead

open Examples (A)
open Counting (D)
open Twin (Slots Under Test)

def pulse (s : Test) (keep enabled : Bool) (h : Endo) (X : Tail) : Spine :=
  if keep then
    idleTail X (fun z => h (liveTail s X (if enabled then h else id) (fun _ => z)))
  else
    idleTail X (fun z => h ((if enabled then fun r => idleTail X (fun _ => r) else id) z))

variable {Γ : Ctx} {w u : Tm (Under Γ) A} {z : Slots Γ} {s : Test} {e : Inputs Γ}
  {v : Tm Γ A} {b : Bool}

theorem Built.pulseAt {h : Exp Γ D} {x : Exp Γ XTy} (a : Built h)
    (g : Built x) (s : Test) (b : Bool) (d : Nat) :
    Built (Γ := Γ) (a := A) (fun m e => pulse s b (m d) (h m e) (x m e)) := by
  cases b
  · exact a.outer g _
  · let y : Exp Γ D := fun m e z =>
      h m e (liveTail s (x m e) (if m d then h m e else id) (fun _ => z))
    have p : Built y := by
      apply Built.close (a := A) (b := A)
      exact (a.ren shift).inner (g.ren shift) s (.var .vz) d
    exact g.idle p

theorem OptionAt.enabled (h : OptionAt z w b v) (a : Active s z e) (p : Stable w u) :
    pulse s b true (e z.h) (onTail e u) = eval rigid e (site z u) := by
  rw [a.see]
  cases h with
  | keep => rfl
  | skip r _ => exact (r.live p s e _).symm

theorem OptionAt.disabled (h : OptionAt z w b v) (a : Active s z e) :
    pulse s b false (e z.h) (onTail e w) = eval rigid e v := by
  cases h with
  | skip _ q => exact (drop_eval _ _ _).symm.trans (q.semantic _ _)
  | @keep u p =>
    have y : onTail e u = (fun _ q _ _ _ => idleTail (onTail e w) q) :=
      funext fun r => funext fun q => funext fun c => funext fun d =>
        funext fun f => wipe_eval p e r q c d f
    rw [a.see,y]
    cases s <;> rfl

theorem OptionAt.exact (h : OptionAt z w b v) (a : Active s z e) :
    pulse s b true (e z.h) (onTail e w) = eval rigid e (site z w) :=
  h.enabled a (stable _)

end Matching.RepeatHead
