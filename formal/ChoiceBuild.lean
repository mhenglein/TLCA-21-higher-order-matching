import ChoiceList

/-! Build the pointwise action of a ground template on
functions of any arity. Names may be rigid at any type.
All holes have the same result atom. -/
namespace Matching.Choice

variable {I : Type} {A a b : Ty} {i : Nat} {Γ Δ : Ctx}

def req (A : Ty) : {b : Ty} → Name I b → Ty
  | _, .hole _ => A
  | b, .fixed _ => b

def slot (w : I → Obj A) : {b : Ty} → (s : Name I b) → Obj (req A s)
  | _, .hole j => w j
  | b, .fixed v => (bridge b).up v

def typed (i : Nat) : {b : Ty} → Name I b → Prop
  | .atom j, .hole _ => i = j
  | _, .fixed _ => True

def Fits (i : Nat) (e : Names I Γ) := ∀ {b} (j : Var Γ b), typed i (e j)

theorem base_type {s : Name I b} (h : typed i s) : req (.atom i) s = b := by
  cases s with
  | hole j => exact congrArg Ty.atom h
  | fixed v => rfl

theorem base_slot (s : Name I b) (h : typed i s) (x : I → Spine) :
    cast (congrArg Obj (base_type h)) (slot (A := .atom i) x s) = value x s := by
  cases s with
  | @hole k _ => change i = k at h; subst k; rfl
  | fixed => rfl

theorem cast_eval {a b : Ty} (p : a = b) (t : Tm Δ a) (d : Assignment Tree Δ) :
    eval rigid d (cast (congrArg (Tm Δ) p) t) = cast (congrArg Obj p) (eval rigid d t) := by
  cases p; rfl

def stepTerm : {c : Ty} → (s : Name I c) → Tm Δ (req (a ⇒ b) s) → Tm (a :: Δ) (req b s)
  | _, .hole _, t => .app (ren shift t) (.var .vz)
  | _, .fixed _, t => ren shift t

theorem step_eval (s : Name I A) (t : Tm Δ (req (a ⇒ b) s)) (d : Assignment Tree Δ)
    (w : I → Obj (a ⇒ b)) (h : eval rigid d t = slot w s) (x : Obj a) :
    eval rigid (extend x d) (stepTerm s t) = slot (A := b) (fun i => w i x) s := by
  cases s with
  | hole j =>
    erw [stepTerm,eval,eval_ren]
    exact congrFun h x
  | fixed v =>
    erw [stepTerm,eval_ren]
    exact h

theorem build (A : Ty) (e : Names I Γ) (t : Tm Γ (.atom A.result)) (h : Fits A.result e)
    (v : ∀ {b} (j : Var Γ b), Tm Δ (req A (e j))) :
    ∃ u : Tm Δ A, ∀ (d : Assignment Tree Δ) (w : I → Obj A),
      (∀ {b} (j : Var Γ b), eval rigid d (v j) = slot w (e j)) →
      eval rigid d u = bundle (fun q => eval rigid (assign e q) t) A w := by
  induction A generalizing Δ with
  | atom i =>
    let σ : Sub Γ Δ := fun j => cast (congrArg (Tm Δ) (base_type (h j))) (v j)
    refine ⟨sub σ t,?_⟩
    intro d w r
    erw [eval_sub]
    change eval rigid _ t = eval rigid (assign e w) t
    congr 1
    funext b j
    refine (cast_eval (base_type (h j)) (v j) d).trans ?_
    erw [r]
    exact base_slot (e j) (h j) w
  | arr a b _ ih =>
    obtain ⟨u,q⟩ := ih t h (fun {_} j => stepTerm (a := a) (b := b) (e j) (v j))
    refine ⟨.lam u,?_⟩
    intro d w r
    funext x
    exact q (extend x d) (fun i => w i x) (fun j => step_eval _ _ _ _ (r j) x)

end Matching.Choice
