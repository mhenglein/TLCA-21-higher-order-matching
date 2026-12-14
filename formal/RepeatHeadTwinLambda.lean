import RepeatHeadTwinChoice

/-! Operations for building the two auxiliary callbacks. -/
namespace Matching.RepeatHead

open Examples (A)
open Counting (D)
open Twin (Test)

variable {Γ : Ctx} {x : Exp Γ XTy} {p q u v k : Exp Γ D} {y : Exp Γ A}

theorem Built.useTail (g : Built x) (a : Built p) (b : Built q)
    (d : Built u) (e : Built v) (f : Built k) :
    Built (Γ := Γ) (a := A) (fun m s => x m s (p m s) (q m s) (u m s) (v m s) (k m s)) :=
  ((((g.app a).app b).app d).app e).app f

theorem Built.idle (g : Built x) (b : Built q) :
    Built (Γ := Γ) (a := A) (fun m s => idleTail (x m s) (q m s)) :=
  g.useTail (.same _ _) b (.same _ _) (.same _ _) (.same _ _)

theorem Built.live (g : Built x) (s : Test) (a : Built p) (b : Built q) :
    Built (Γ := Γ) (a := A) (fun m e => liveTail s (x m e) (p m e) (q m e)) := by
  have i := Built.same Γ 0
  cases s
  · exact g.useTail a b i a a
  · exact g.useTail a b a i i
  · exact g.useTail a b i a i

theorem Built.reset (g : Built y) :
    Built (Γ := Γ) (a := D) (fun m s _ => y m s) := by
  apply Built.close (a := A) (b := A)
  exact g.ren shift

theorem Built.comp (a : Built p) (b : Built q) :
    Built (Γ := Γ) (a := D) (fun m s z => p m s (q m s z)) := by
  apply Built.close (a := A) (b := A)
  exact (a.ren shift).app ((b.ren shift).app (.var .vz))

theorem Built.inner (a : Built p) (g : Built x) (s : Test) (h : Built y) (d : Nat) :
    Built (Γ := Γ) (a := A) (fun m e => p m e
      (liveTail s (x m e) (if m d then p m e else id) (fun _ => y m e))) := by
  let W : Exp Γ (Profile.Callback 0 2) := fun m e c b =>
    p m e (c (liveTail s (x m e) b (fun _ => y m e)))
  have w : Built W := by
    apply Built.close (a := D) (b := D ⇒ A)
    apply Built.close (a := D) (b := A)
    exact (a.ren (prev 0)).app ((Built.var (.vs .vz)).app
      ((g.ren (prev 0)).live s (.var .vz) (h.reset.ren (prev 0))))
  exact Built.call d w

theorem Built.outer (a : Built p) (g : Built x) (d : Nat) :
    Built (Γ := Γ) (a := A) (fun m e => idleTail (x m e)
      (fun z => p m e ((if m d then fun r => idleTail (x m e) (fun _ => r) else id) z))) := by
  let W : Exp Γ (Profile.Callback 0 2) := fun m e c b =>
    idleTail (x m e) (fun z => c (p m e (b z)))
  have w : Built W := by
    apply Built.close (a := D) (b := D ⇒ A)
    apply Built.close (a := D) (b := A)
    exact (g.ren (prev 0)).idle ((Built.var (.vs .vz)).comp
      ((a.ren (prev 0)).comp (.var .vz)))
  exact Built.call d w

end Matching.RepeatHead
