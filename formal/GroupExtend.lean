import GroupMany

/-! Separating a higher-order value from a monotone test by using
all of its arguments as new locals. -/
namespace Matching.Group

variable {P : Arena} {X : Type} {a b : Ty} {r : X → Obs P} {S : Rel X}

def Mono (r : Obs P) (f : D P a → Prop) :=
  ∀ x y, Le r x y → f x → f y

def Sep (P : Arena) (a : Ty) :=
  ∀ {X : Type} (r : X → Obs P) (S : Rel X) (v : X → D P a), Good r S a v →
    ∀ f : X → D P a → Prop, (∀ x, Mono (r x) (f x)) →
      (∀ w, Template r S w → S (fun x => f x (w x))) → S (fun x => f x (v x))

def Applied (P : Arena) (a : Ty) :=
  ∀ {X : Type} {r : X → Obs P} {S : Rel X} {b : Ty}
    {f : X → D P (a ⇒ b)} {v : X → D P a},
    Good r S (a ⇒ b) f → Good r S a v → Good r S b (fun x => ap (f x) (v x))

theorem on_arguments (a : Ty) (v : X → D P a)
    (g : Good r S a v) (e : X → Env P (stack a))
    (z : ∀ {b} (j : Var (stack a) b), Good r S b (fun x => e x j))
    (ih : ∀ b : Ty, b.order < a.order → Applied P b)
    (eq : a.result = P.i) : S (fun x => Hit (r x) (out a (v x) (e x))) := by
  induction a with
  | atom _ => exact g eq
  | arr a b _ h =>
    have p : Good r S b (fun x => ap (v x) (e x .vz)) :=
      ih a (by simp only [Ty.order]; omega) g (z .vz)
    exact h _ p (fun x => rest (e x)) (fun j => z (.vs j))
      (fun t k => ih t (by simp only [Ty.order]; omega)) eq

def sweep (r : Obs P) (f : D P a → Prop) (u : Env P (stack a) → Prop) :=
  ∃ v, f v ∧ ∀ e, Hit r (out a v e) → u e

theorem sweep_rising (r : Obs P) (f : D P a → Prop) : Rising (sweep r f) := by
  rintro _ _ p ⟨v,g,h⟩
  exact ⟨v,g,fun d t => p _ (h d t)⟩

theorem sweep_exact {o : Obs P} {f : D P a → Prop} (p : Mono o f) (v : D P a) :
    sweep o f (fun e => Hit o (out a v e)) = f v := by
  apply propext
  constructor
  · rintro ⟨w,q,k⟩
    exact p w v ((observe _).mpr (fun _ => k)) q
  · exact fun w => ⟨v,w,fun _ t => t⟩

theorem spare_ok (K : Sig) (Γ : Ctx) (a : Ty) : Uses K (spare Γ a) := by
  induction a generalizing Γ with
  | atom i => exact Or.inr ⟨i,rfl,rfl⟩
  | arr _ _ _ h => exact h _

theorem closed {t : Tm [] a} (p : Uses P.K t) :
    Template r S (fun _ => name t p) :=
  ⟨Empty,emptyFew,_,zeroTape r S,.atom t p,fun _ => rfl⟩

theorem aux_close {j : Nat} {v : X → Env P (stack a) → D P (.atom j)}
    (eq : j = a.result)
    (p : Local r S v) :
    ∃ w, Template r S (a := a) w ∧
      ∀ x d, Hit (r x) (v x d) = Hit (r x) (out a (w x) d) := by
  subst j
  obtain ⟨I,t,u,g,E,h⟩ := p
  obtain ⟨f,y⟩ := E.close (a := a)
  exact ⟨_,⟨I,t,u,g,f,fun _ => rfl⟩,fun x d => by rw [h,y]⟩

theorem separate (ih : ∀ b : Ty, b.order < a.order → Applied P b) : Sep P a := by
  intro X r S v p f inc done
  by_cases e : a.result = P.i
  · have g := on_arguments a _ (lift p (stack a)) (fun z => z.2)
      (fun j => generic j) ih e
    have good : Accepts r S (fun x => sweep (r x) (f x)) := by
      intro y u
      obtain ⟨w,b,k⟩ := aux_close (a := a) e.symm u
      have eq := funext (fun x => (congrArg (sweep (r x) (f x)) (funext (k x))).trans
        (sweep_exact (inc x) (w x)))
      exact (congrArg S eq).mpr (done w b)
    have w := g _ (fun x => sweep_rising (r x) (f x)) good
    exact (congrArg S (funext (fun x => sweep_exact (inc x) (v x)))).mp w
  · let t := fun _ : X => name (P := P) (spare [] a) (spare_ok _ _ _)
    have g (x) (u w : D P a) := inc x u w ((observe _).mpr (fun q => (e q).elim))
    have eq : (fun x => f x (t x)) = fun x => f x (v x) :=
      funext (fun x => propext ⟨g x _ _,g x _ _⟩)
    exact (congrArg S eq).mp (done t (closed _))

end Matching.Group
