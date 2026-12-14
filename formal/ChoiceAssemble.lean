import ChoiceBuild

/-! Combine expressions with different name contexts and one
common input. In particular one varying child and all fixed
siblings give an ordinary expression on the same input. -/
namespace Matching.Choice

variable {I : Type} {Γ Δ : Ctx} {A B a : Ty}

theorem eval_left (e : Frame B Γ) (d : Frame B Δ) (t : Tm Γ a) (v : Obj B) :
    eval rigid (data (join e d) v) (ren (left Δ) t) = eval rigid (data e v) t := by
  simp only [eval_ren,data,join_left]; rfl

theorem eval_right (e : Frame B Γ) (d : Frame B Δ) (t : Tm Δ a) (v : Obj B) :
    eval rigid (data (join e d) v) (ren (right Γ) t) = eval rigid (data d v) t := by
  simp only [eval_ren,data,join_right]; rfl

theorem gather (e : Names I Γ) (p : ∀ {b} (j : Var Γ b), Map B (req A (e j))) :
    ∃ Δ, ∃ d : Frame B Δ, ∃ t : ∀ {b} (j : Var Γ b), Tm Δ (req A (e j)),
      ∀ (x : Obj B) {b} (j : Var Γ b), eval rigid (data d x) (t j) = (p j).act x := by
  induction Γ with
  | nil => exact ⟨[],(fun j => nomatch j),(fun j => nomatch j),by intro _ _ j; cases j⟩
  | cons b Γ ih =>
    obtain ⟨Δ,d,t,q⟩ := ih (fun j => e (.vs j)) (fun j => p (.vs j))
    let f := p .vz
    let u : ∀ {a} (j : Var (b :: Γ) a), Tm (f.ctx ++ Δ) (req A (e j))
      | _, .vz => ren (left Δ) f.term
      | _, .vs j => ren (right f.ctx) (t j)
    refine ⟨_,join f.env d,u,?_⟩
    intro x a j
    cases j with
    | vz => exact eval_left _ _ _ _
    | vs j => exact (eval_right _ _ _ _).trans (q x j)

def item (h : I → Map B A) : {b : Ty} → (s : Name I b) → Map B (req A s)
  | _, .hole j => h j
  | b, .fixed s => ⟨(fun _ => .name s),(.var (.vz : Var [b] b))⟩

theorem item_act (h : I → Map B A) (s : Name I a) (x : Obj B) :
    (item h s).act x = slot (fun j => (h j).act x) s := by cases s <;> rfl

structure Pattern (I : Type) (A : Ty) where
  {ctx : Ctx}
  names : Names I ctx
  term : Tm ctx (.atom A.result)
  valid : Fits A.result names

def Pattern.apply (p : Pattern I A) (x : I → Obj A) :=
  bundle (fun q => eval rigid (assign p.names q) p.term) A x

theorem Pattern.comp (p : Pattern I A) (h : I → Map B A) :
    ∃ f : Map B A, ∀ x, f.act x = p.apply (fun j => (h j).act x) := by
  obtain ⟨Δ,d,t,q⟩ := gather (A := A) p.names (fun j => item h (p.names j))
  obtain ⟨u,r⟩ := build _ _ p.term p.valid (@t)
  refine ⟨⟨d,u⟩,fun x => ?_⟩
  exact r (data d x) _ (fun j => (q x j).trans (item_act _ _ _))

end Matching.Choice
