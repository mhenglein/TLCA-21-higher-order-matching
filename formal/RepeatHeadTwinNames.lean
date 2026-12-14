import RepeatHeadTwinSite

/-! Every edit will respect agreement on all variables used by the
old subtree, even when another edit is made higher up the path. -/
namespace Matching.RepeatHead

open Twin (Slots Under deeper)
open Examples (A)

def Same : {Γ : Ctx} → {a : Ty} → Tm Γ a → Inputs Γ → Inputs Γ → Prop
  | _, _, .var x, e, g => e x = g x
  | _, _, .con _, _, _ => True
  | _, _, .app f t, e, g => Same f e g ∧ Same t e g
  | _, _, .lam t, e, g => ∀ u, Same t (extend u e) (extend u g)

def Stable (t u : Tm Γ a) := ∀ e g, Same t e g → eval rigid e u = eval rigid g u

variable {Γ : Ctx} {a b : Ty} {t u : Tm Γ a} {e g : Inputs Γ}

theorem stable (t : Tm Γ a) : Stable t t := by
  induction t with
  | var _ => exact fun _ _ p => p
  | con _ => exact fun _ _ _ => rfl
  | app _ _ l r => intro e g p; rw [eval,eval,l e g p.1,r e g p.2]
  | lam _ ih => exact fun _ _ p => funext fun x => ih _ _ (p x)

theorem Stable.app {f j : Tm Γ (a ⇒ b)} (p : Stable f j) (l : Stable t u) :
    Stable (.app f t) (.app j u) :=
  by intro e g h; rw [eval,eval,p e g h.1,l e g h.2]

theorem Stable.lam {x y : Tm (a :: Γ) b} (h : Stable x y) :
    Stable (.lam x) (.lam y) :=
  fun _ _ p => funext fun v => h _ _ (p v)

variable {z : Slots Γ} {w v : Tm (Under Γ) A}

theorem Same.h (p : Same (site z w) e g) : e z.h = g z.h :=
  (p.1.2 id id).1

theorem Same.deeper (p : Same (site z w) e g) (a b c d f : Endo) :
    Same w (deeper e a b c d f) (deeper g a b c d f) :=
  (((((p.2 a b).2 c d).1.2) f).2.2)

theorem Same.outside (p : Same (site z w) e g) :
    program (e z.c) (e z.v) (e z.y) (e z.s) (e z.h) =
      program (g z.c) (g z.v) (g z.y) (g z.s) (g z.h) := by
  have c : e z.c = g z.c := p.1.1
  have v : e z.v = g z.v := (p.2 id id).1.1
  have y : e z.y = g z.y := ((p.2 id id).2 id id).1.1
  have s : e z.s = g z.s := ((((p.2 id id).2 id id).1.2) id).1.1.1
  simp only [c,v,y,s,p.h]

theorem Stable.site (p : Stable w v) (z : Slots Γ) :
    Stable (RepeatHead.site z w) (RepeatHead.site z v) := by
  intro e g s
  rw [site_run,site_run]
  exact congr s.outside (by funext a b c d f; exact p _ _ (s.deeper a b c d f))

end Matching.RepeatHead
