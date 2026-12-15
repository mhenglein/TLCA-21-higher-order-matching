import Focus

/-! Logical relations for the full normalizer. At the selected atom,
    ground comparison has only two cases. At every other atom keep
    the structure and inspect the selected subtrees independently. -/
namespace Matching.Focus
variable {w : Watch} {Γ Δ : Ctx} {a b : Ty} {i : Nat} {x y : Obj a}

def Hit (w : Watch) (s : Spine) := s w.slot = w.tag

def Rel (w : Watch) : (a : Ty) → Obj a → Obj a → Prop
  | .atom i, s, t =>
    if i = w.atom then Hit w s → Hit w t else ∀ d, Link w none d (s d) (t d)
  | a ⇒ b, f, g => ∀ x y, Rel w a x y → Rel w b (f x) (g y)

theorem bit {s t : Spine} :
    Rel w (.atom w.atom) s t ↔ (Hit w s → Hit w t) := by
  change (if w.atom = w.atom then (Hit w s → Hit w t) else ∀ d, Link w none d (s d) (t d)) ↔ _
  rw [ite_eq_left rfl]

theorem view (ok : clearBelow w.atom w.tag = true) (a : Ty) :
    (∀ x y, Rel w a x y → ∀ n, Link w (mark w.atom a) n
      ((bridge a).down x n) ((bridge a).down y n)) ∧
    (∀ s t, (∀ n, Link w none n (s n) (t n)) →
      Rel w a ((bridge a).up s) ((bridge a).up t)) := by
  induction a with
  | atom i =>
    constructor
    · intro x y h n
      rw [mark,Ty.result,Ty.arity]
      rw [Rel] at h
      by_cases m : i = w.atom
      · rw [ite_eq_left m] at h ⊢
        apply Link.watch
        intro e
        subst n
        exact h
      · rw [ite_eq_right m] at h ⊢
        exact h n
    · intro s t h
      rw [Rel]
      split
      · intro e
        exact (unchanged (h w.slot) ((show s w.slot = w.tag from e).symm ▸ ok)).symm.trans e
      · exact h
  | arr a b ha hb =>
    constructor
    · intro x y h n
      rw [Rel] at h
      apply Link.lam
      rw [advance]
      have p := ha.2 (fun _ => .var n) _ (fun _ => .var)
      exact hb.1 _ _ (h _ _ p) (n+1)
    · intro s t h
      rw [Rel]
      intro x y e
      exact hb.2 (fun n => .app a (s n) ((bridge a).down x n))
        (fun n => .app a (t n) ((bridge a).down y n))
        (fun n => .app (h n) (ha.1 x y e n))

def Aligned (w : Watch) (e f : Assignment Tree Γ) :=
  ∀ {a} (i : Var Γ a), Rel w a (e i) (f i)

theorem add {e f : Assignment Tree Γ} (p : Aligned w e f)
    (h : Rel w a x y) : Aligned w (extend x e) (extend y f) := by
  intro b i
  cases i with
  | vz => exact h
  | vs j => exact p j

theorem term (ok : clearBelow w.atom w.tag = true) (t : Tm Γ a)
    (e f : Assignment Tree Γ) (p : Aligned w e f) :
    Rel w a (eval rigid e t) (eval rigid f t) := by
  induction t with
  | var i => exact p i
  | con i => exact (view ok _).2 (fun _ => .con i) _ (fun _ => .con)
  | app g t l r =>
    have u := l e f p
    rw [Rel] at u
    exact u _ _ (r _ _ p)
  | lam t ih =>
    rw [Rel]
    intro x y h
    exact ih _ _ (add p h)

def Compare (i : Nat) (t u : Tm Γ a) :=
  ∀ w : Watch, w.atom = i → clearBelow w.atom w.tag = true →
    ∀ e f : Assignment Tree Γ, Aligned w e f →
      Rel w a (eval rigid e t) (eval rigid f u)

theorem ground (t u : Tm [] a) (p : Compare i t u) (h : Safe i a (nf t)) : nf t = nf u := by
  apply recover (n := 0) h
  intro d c ok
  let w : Watch := ⟨i,d,c⟩
  have v := p w rfl ok reflectVars reflectVars (by intro _ x; cases x)
  exact (view (w := w) ok a).1 _ _ v 0

theorem closed (t u : Tm Γ a) (p : Compare i t u) (σ : Sub Γ []) :
    Compare i (sub σ t) (sub σ u) := by
  intro w m ok e f g
  rw [eval_sub,eval_sub]
  exact p w m ok _ _ (fun j => term ok (σ j) _ _ g)

theorem applied {v v' : Tm Γ a} (p : Compare i v v') (f : Tm Γ (a ⇒ b)) :
    Compare i (.app f v) (.app f v') := by
  intro w m ok e g z
  have q := term ok f _ _ z
  rw [Rel] at q
  exact q _ _ (p _ m ok _ _ z)

end Matching.Focus
