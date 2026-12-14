import VisitLocal
import StretchProbe

namespace Matching.Visit

open Saturation (Form)
open StretchOps (Context Scale Alphabet scaled_head count step_count)
open Ground (expense)

structure Valid (F : Frame) (M : Nat) (A : Sig) (q : Bool) (t : Tm Γ a) : Prop where
  symbols : Alphabet F M A
  context : Context F M Γ
  scale : Scale F M a
  form : Form t q
  use : Uses A t
  min : Best F A q t

variable {Γ : Ctx} {a b : Ty} {q : Bool} {F : Frame} {M : Nat} {A : Sig}
  {f : Tm Γ (a ⇒ b)} {t : Tm Γ a} {s : Tm (a :: Γ) b}

theorem Valid.left (h : Valid F M A q (.app f t)) : Valid F M A false f :=
  have e := (parts h.form).1
  ⟨h.symbols,h.context,scaled_head h.symbols h.context h.use.1 e,e,h.use.1,
    h.min.first h.form h.use.2⟩

theorem Valid.right (h : Valid F M A q (.app f t)) : Valid F M A true t :=
  ⟨h.symbols,h.context,h.left.scale.split.1,(parts h.form).2,h.use.2,h.min.second h.form h.use.1⟩

theorem Valid.lam (h : Valid F M A q (.lam s)) : Valid F M A true s := by
  have r := h.form
  cases q with
  | false => change Head _ at r; cases r
  | true =>
    change Long _ at r
    cases r with
    | lam l =>
      exact ⟨h.symbols,h.context.enter h.scale.split.1,h.scale.split.2,l,h.use,h.min.under⟩

theorem Valid.asLong {w : Tm Γ (.atom i)} (h : Valid F M A q w) : Valid F M A true w := by
  cases q
  · have e : Long w := .base h.form
    refine ⟨h.symbols,h.context,h.scale,e,h.use,?_⟩
    exact fun u l k p => h.min u (ends l) k p
  · exact h

end Matching.Visit
