import Visible

/-! Try to undo eta expansion. The candidate may mention an erased
    binder, so fill that binder by a spare and require conversion. -/
namespace Matching.Exposure

variable {Γ : Ctx} {a b : Ty}

def guess (v : Tm (a :: Γ) b) : Tm Γ (a ⇒ b) :=
  match v with
  | @Tm.app _ c _ f _ =>
    if e : c = a then (congrArg (fun d => d ⇒ b) e) ▸ sub (single (spare Γ a)) f
    else .lam v
  | _ => .lam v

def unwrap (v : Tm (a :: Γ) b) :=
  if check (.lam v) (guess v) then guess v else .lam v

def shorten : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _,_,.var i => .var i
  | _,_,.con n => .con n
  | _,_,.lam v => unwrap (shorten v)
  | _,_,.app f x => .app (shorten f) (shorten x)

theorem shortening (t : Tm Γ a) : Conv t (shorten t) := by
  induction t with
  | var | con => exact .refl _
  | app _ _ l r => exact .app l r
  | lam v h =>
    apply (Conv.lam h).trans
    rw [shorten,unwrap]
    split
    · next q => exact check_iff.mp q
    · exact .refl _

theorem eta (f : Tm Γ (a ⇒ b)) :
    unwrap (.app (ren shift f) (.var .vz)) = f := by
  have e : guess (.app (ren shift f) (.var (.vz : Var (a :: Γ) a))) = f := by
    simp only [guess,sub_ren]
    exact sub_id f
  rw [unwrap,e,ite_eq_left (check_iff.mpr (Conv.eta _).symm)]

end Matching.Exposure
