import Factor

/-! Replace a realizable argument by an actual closed term while
    preserving dependence on a distinguished input bit. -/
namespace Matching.Switch
open Cellular
variable {a b : Ty} {i : Nat}

abbrev Pair := Bool → Bool
def bits (x y : Bool) : Pair := fun j => if j then y else x

def Routed (a : Ty) (f : Pair → V a) := Route Selects a f

def Exchange (a : Ty) (x : V a) (t : Tm [] a) :=
  Routed a (fun p => if p true then x else run t nil)

/-- A second independent bit switches off all ground parameters
    supplied in a semantic realization. -/
theorem close {x : V a} (h : Real a x) : ∃ t : Tm [] a, Exchange a x t := by
  induction h with
  | bit j v =>
    refine ⟨.con 0,?_⟩
    cases v
    · exact Or.inl ⟨false,by intro p; cases h : p true <;> simp only [h,↓reduceIte] <;> rfl⟩
    · exact Or.inr ⟨true,by intro p; cases h : p true <;> simp only [h,↓reduceIte] <;> rfl⟩
  | @term Γ a t e h ih =>
    let σ : Sub Γ [] := fun j => Classical.choose (ih j)
    let w (p : Pair) : Assignment Bits Γ :=
      fun j => if p true then e j else run (σ j) nil
    have q := routed_term (constants (I := Bool)) t w
      (fun j => Classical.choose_spec (ih j))
    refine ⟨sub σ t,?_⟩
    have u : (fun p : Pair => if p true then eval off e t else run (sub σ t) nil) =
        (fun p => eval off (w p) t) := by
      funext p
      unfold run
      rw [eval_sub]
      cases l : p true <;> simp only [w,l,↓reduceIte] <;> rfl
    unfold Exchange
    rw [u]
    exact q

/-- If the first input is visible when the second bit is on, it
    remains visible with that bit off. Arguments at further arrow
    types are tested at the same realizable value on both sides. -/
theorem change {f : Pair → V a} (r : Routed a f) (l : ∀ p, Real a (f p))
    (h : ¬ Le i a (f (bits true true)) (f (bits false true))) :
    ¬ Le i a (f (bits true false)) (f (bits false false)) := by
  induction a with
  | atom j =>
    change Selects f at r
    rcases r with ⟨v,k⟩ | ⟨m,k⟩
    · rw [k,k] at h; exact False.elim (h (fun _ p => p))
    · cases m
      · rw [k,k] at h ⊢; exact h
      · rw [k,k] at h; exact False.elim (h (fun _ p => p))
  | arr a b _ ih =>
    intro z
    apply h
    apply promote (l _)
    intro y
    apply Classical.byContradiction
    intro n
    have g : Routed b (fun p => f p y.val) :=
      r (fun _ => y.val) (y.property.routed constants)
    exact ih g (fun p => (l p).ap y.property) n (z y y (y.property.self i))

def Sensitive (t : Tm [] (.atom i ⇒ a)) :=
  ¬ Le i a (run t nil true) (run t nil false)

theorem needed {t : Tm [] (.atom i ⇒ a)} (h : Solvable (Factor.decoder t)) : Sensitive t := by
  obtain ⟨g,e⟩ := (Factor.decoded _).mp h
  have z := e.semantic off (raw nil)
  have p := congrFun z true
  have q := congrFun z false
  simp only [Factor.comp,eval,eval_ren,extend,shift,ident] at p q
  intro m
  have v := run_real t nil
  have y := (run_real g nil).self i ⟨_,v.ap (.bit _ true)⟩ ⟨_,v.ap (.bit _ false)⟩ m
  exact Bool.false_ne_true (q.symm.trans (y rfl p))

def useArg (u : Tm [] a) (b : Ty) : Tm [] ((a ⇒ b) ⇒ b) :=
  .lam (.app (.var .vz) (ren shift u))

def feed (t : Tm [] (.atom i ⇒ a ⇒ b)) (u : Tm [] a) :=
  Factor.comp (useArg u b) t

theorem run_feed (t : Tm [] (.atom i ⇒ a ⇒ b)) (u : Tm [] a) (x : Bool) :
    run (feed t u) nil x = run t nil x (run u nil) := by
  simp only [run,feed,Factor.comp,useArg,eval,eval_ren,extend,shift]
  rfl

theorem reduce {t : Tm [] (.atom i ⇒ a ⇒ b)} (h : Sensitive t) :
    ∃ u : Tm [] a, Sensitive (feed t u) := by
  have w := run_real t nil
  have z : ∃ u : D a, ¬ Le i b (run t nil true u.val) (run t nil false u.val) := by
    apply Classical.byContradiction
    intro n
    exact h (promote (w.ap (.bit _ false))
      (fun x => Classical.byContradiction fun m => n ⟨x,m⟩))
  obtain ⟨x,k⟩ := z
  obtain ⟨u,e⟩ := close x.property
  let args (p : Pair) := if p true then x.val else run u nil
  let f (p : Pair) := run t nil (p false) (args p)
  have r : Routed b f := w.routed constants _ (coordinates false) args e
  have l (p : Pair) : Real b (f p) := by
    apply (w.ap (.bit _ (p false))).ap
    unfold args
    split
    · exact x.property
    · exact run_real u nil
  refine ⟨u,?_⟩
  unfold Sensitive
  rw [run_feed,run_feed]
  exact change r l k

theorem identity {t : Tm [] (.atom i ⇒ .atom i)} (h : Sensitive t) :
    Conv t (ident (.atom i) []) := by
  have p : run t nil true = true := by
    apply Classical.byContradiction
    exact fun n => h (fun _ q => False.elim (n q))
  obtain ⟨v,m,l,_⟩ := normal_exists t
  cases l with
  | @lam _ _ _ body k =>
    have x := congrFun (m.semantic off (raw nil)) true
    have y : eval off (@extend [] (.atom i) Bits true (raw nil)) body = true := x.symm.trans p
    have c : off = paint (ink (.var 0)) := by
      funext a n; cases a <;> rfl
    have z : @extend [] (.atom i) Bits true (raw nil) = @raw [.atom i] (lit (.var 0)) := by
      funext _ j
      cases j with
      | vz => rfl
      | vs j => cases j
    rw [c,z] at y
    have a : code (.var (.vz : Var [.atom i] (.atom i))) = code body :=
      ((leaf body k (.var 0)).mp y).2
    rw [← code_inj a] at m
    exact m

theorem enough {t : Tm [] (.atom i ⇒ a)} (h : Sensitive t) :
    Solvable (Factor.decoder t) := by
  induction a with
  | atom j =>
    have e : j = i := Classical.byContradiction fun n => h (fun e => False.elim (n e))
    subst j
    apply (Factor.decoded _).mpr
    exact ⟨ident _ [],(conv_iff.mpr (show nf (Factor.comp (ident _ []) t) = nf t by
      have y : eval rigid reflectVars (Factor.comp (ident _ []) t) = eval rigid reflectVars t := by
        funext x; rw [Factor.evaluate]; rfl
      rw [nf,nf,y])).trans (identity h)⟩
  | arr a b _ ih =>
    obtain ⟨u,q⟩ := reduce h
    obtain ⟨g,m⟩ := (Factor.decoded _).mp (ih q)
    apply (Factor.decoded _).mpr
    exact ⟨_,(Factor.after (.refl (Factor.comp (useArg u b) t)) g).trans m⟩

theorem exact_decoder (t : Tm [] (.atom i ⇒ a)) :
    Solvable (Factor.decoder t) ↔ Sensitive t := ⟨needed,enough⟩

end Matching.Switch
