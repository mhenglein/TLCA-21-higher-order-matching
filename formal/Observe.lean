import Dependence

namespace Matching.Ground

variable {F : Frame} {a b : Ty} {Γ Δ : Ctx}

/-- At higher types we test functions only on related inputs. An arbitrary
    entry of the full function table could inspect many independent bits. -/
def Eqv (F : Frame) : (a : Ty) → F.Value a → F.Value a → Prop
  | .atom _, x, y => x = y
  | .arr a b, f, g => Fixed F (a ⇒ b) f ∧ Fixed F (a ⇒ b) g ∧
      ∀ u v, Eqv F a u v → Eqv F b (f u) (g v)

variable {x y z : F.Value a}

theorem fixed_left (h : Eqv F a x y) : Fixed F a x := by
  cases a with
  | atom _ => exact fixed_base _
  | arr _ _ => exact h.1

theorem symmetric (h : Eqv F a x y) : Eqv F a y x := by
  induction a with
  | atom _ => exact Eq.symm h
  | arr a b ha hb =>
    rw [Eqv] at h ⊢
    exact ⟨h.2.1,h.1,fun u v e => hb (h.2.2 v u (ha e))⟩

theorem compose (h : Eqv F a x y) (k : Eqv F a y z) : Eqv F a x z := by
  induction a with
  | atom _ => exact Eq.trans h k
  | arr a b ha hb =>
    rw [Eqv] at h k ⊢
    exact ⟨h.1,k.2.1,fun u v e =>
      hb (h.2.2 u u (ha e (symmetric e))) (k.2.2 u v e)⟩

theorem eqv_view (F : Frame) (a : Ty) :
    (∀ x y, Eqv F a x y → (F.view a).down x = (F.view a).down y) ∧
    (∀ s, Eqv F a ((F.view a).up s) ((F.view a).up s)) := by
  induction a with
  | atom i => exact ⟨fun _ _ h => congrArg F.read h,fun _ => rfl⟩
  | arr a b ha hb =>
    constructor
    · intro x y e
      rw [Eqv] at e
      funext n
      have q := hb.1 _ _ (e.2.2 _ _ (ha.2 (fun _ => some (.var n))))
      exact congrArg (Option.map Code.lam) (congrFun q (n+1))
    · intro s
      rw [Eqv]
      refine ⟨fixed_up _ _ _,fixed_up _ _ _,?_⟩
      intro x y e
      have h := ha.1 x y e
      change Eqv F b ((F.view b).up (fun n => Frame.combine a (s n) ((F.view a).down x n)))
        ((F.view b).up (fun n => Frame.combine a (s n) ((F.view a).down y n)))
      rw [h]
      exact hb.2 _

def Aligned (F : Frame) (e f : Assignment F.Base Γ) :=
  ∀ {a} (i : Var Γ a), Eqv F a (e i) (f i)

theorem extend_aligned {e f : Assignment F.Base Γ}
    (h : Aligned F e f) (p : Eqv F a x y) :
    Aligned F (extend x e) (extend y f) := by
  intro b i
  cases i with
  | vz => exact p
  | vs i => exact h i

def Agree (F : Frame) (s t : Tm Γ a) :=
  ∀ e f : Assignment F.Base Γ, Aligned F e f →
    Eqv F a (eval F.interp e s) (eval F.interp f t)

theorem app {s t : Tm Γ (a ⇒ b)} {u v : Tm Γ a}
    (p : Agree F s t) (q : Agree F u v) : Agree F (.app s u) (.app t v) := by
  intro e f h
  have z := p e f h
  rw [Eqv] at z
  exact z.2.2 _ _ (q e f h)

theorem lam {s t : Tm (a :: Γ) b} (p : Agree F s t) :
    Agree F (.lam s) (.lam t) := by
  intro e f h
  rw [Eqv]
  refine ⟨fixed_term _ _ _ (fun i => fixed_left (h i)),
    fixed_term _ _ _ (fun i => fixed_left (symmetric (h i))),?_⟩
  exact fun _ _ q => p _ _ (extend_aligned h q)

theorem itself (F : Frame) (t : Tm Γ a) : Agree F t t := by
  induction t with
  | var i => exact fun _ _ h => h i
  | con _ => exact fun _ _ _ => (eqv_view F _).2 _
  | app _ _ ih ih' => exact app ih ih'
  | lam _ ih => exact lam ih

theorem chain {s t u : Tm Γ a} (h : Agree F s t) (k : Agree F t u) :
    Agree F s u := by
  intro e f p
  exact compose (h e f p) (k f f (fun i => compose (symmetric (p i)) (p i)))

theorem weaken {s t : Tm Γ a} (h : Agree F s t) (ρ : Ren Γ Δ) :
    Agree F (ren ρ s) (ren ρ t) := by
  intro e f p
  rw [eval_ren,eval_ren]
  exact h _ _ (fun i => p (ρ i))

theorem equivalent {t u : Tm [] a} (h : Agree (frame u) t u) : Conv t u := by
  let F := frame u
  have z := (eqv_view F a).1 _ _ (h F.env F.env (by intro _ i; cases i))
  have e : F.observe t = F.observe u := congrFun z 0
  have good : F.observe u = some (nf u) := (F.accurate_nf u).2
      ⟨fun _ m => m,Nat.lt_succ_self _⟩
  exact conv_iff.mpr (((F.accurate_nf t).1 _ (e.trans good)).symm)

theorem replace {P : Problem} {σ τ : Candidate P} (s : Solves P σ)
    (h : ∀ {b} (i : Var P.unknowns b), Agree (frame P.rhs) (σ i) (τ i)) :
    Solves P τ := by
  apply equivalent
  let F := frame P.rhs
  have p : Agree F (sub τ P.lhs) (sub σ P.lhs) := by
    intro e f q
    rw [eval_sub,eval_sub]
    apply itself
    exact fun i => symmetric (h i f e (fun j => symmetric (q j)))
  apply chain p
  intro e f q
  rw [s.semantic]
  exact itself F _ _ _ q

end Matching.Ground
