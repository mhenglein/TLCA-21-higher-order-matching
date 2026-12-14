import ForkTransport

/-! A single selected test of one original variable suffices to witness
the failure on a distinguished row, under the three-row hypotheses.
The outer induction treats any inside continuation, including one
without a term. No bound on the types of probes is required. -/
namespace Matching.Fork

open Rows CallDemand RootBit

variable {F : Frame} {K : Sig} {d : Nat} {h : 2 ≤ d} {G : Goal}
  {a b : Ty} {t : Test F K h G} {J : Ty → Prop}

def Head (t : Test F K h G) (J : Ty → Prop) (a : Ty) (x : Fin t.w.n → F.Value a) :=
  (J a ∧ Common t a x) ∨ Reflected t a x

def Body (t : Test F K h G) (J : Ty → Prop) (a : Ty) (x : Fin t.w.n → F.Value a) :=
  (J a → Common t a x) ∧ Quoted t a x

def Step (t : Test F K h G) (J : Ty → Prop) :=
  ∀ {a b}, J (a ⇒ b) → J a ∧ J b ∧ Through t a

theorem bind (s : Step t J) {f : Fin t.w.n → F.Value (a ⇒ b)}
    (ih : ∀ x, Inside F K h a x → Head t J a (fun _ => x) →
      Body t J b (fun i => f i x)) :
    Body t J (a ⇒ b) f := by
  constructor
  · intro g q u
    have e := s g
    exact (ih q.1 u.1 (.inl ⟨e.1,constant _ _ _⟩)).1 e.2.1 q.2 u.2
  · intro n c p ok
    let y := (F.view a).up (fun _ => some (.var n))
    have r := (ih y (probe F K h _ _) (.inr (symbol _ _ _))).2
    have seed := ok t.seed t.mem
    change ((F.view b).down (f t.seed y) (n+1)).map Code.lam = some c at seed
    obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp seed
    refine Option.map_eq_some_iff.mpr ⟨z,r (n+1) z (body p) ?_,rfl⟩
    intro i m
    obtain ⟨w,e,g⟩ := Option.map_eq_some_iff.mp (ok i m)
    cases g
    exact e

theorem along (k : NoFork t) (s : Step t J) {w : World F.Base d}
    {v : Fin w.n → F.Value a} {q : Bool} (p : Der K F.interp d w a v q)
    (r : Fin t.w.n → Fin w.n)
    (u : ∀ {b x}, w.given b x → Avail t b (fun i => x (r i)))
    (g : ∀ {b x}, w.given b x → Head t J b (fun i => x (r i))) :
    (if q then Body t J else Head t J) a (fun i => v (r i)) := by
  induction p with
  | var hv => exact g hv
  | @con _ _ j _ => exact Or.inr (symbol _ _ (fun _ => some (.con j)))
  | app pf px ihf ihx =>
    have hf : Avail t _ _ := substitute pf r u
    have hx : Avail t _ _ := substitute px r u
    have arg := ihx r u g
    rcases ihf r u g with ⟨bound,e⟩ | e
    · have z := s bound
      exact Or.inl ⟨z.2.1,active_app k z.2.2 hf hx e (arg.1 z.1)⟩
    · exact Or.inr (reflected_app hf hx e arg.2)
  | base _ ih =>
    have c := (ih r u g).elim (fun e => e.2) ground
    exact ⟨fun _ => c,quote c⟩
  | @lam w a b f _ ih =>
    apply bind s
    intro x p z
    apply ih t.w.small r (fun _ => x) id
    · intro c y v
      cases v with
      | old e => exact u e
      | fresh => exact fixed t p
    · intro c y v
      cases v with
      | old e => exact g e
      | fresh => exact z

theorem open_fn {w : World F.Base d} {f : Fin w.n → F.Value (a ⇒ b)}
    (p : Der K F.interp d w (a ⇒ b) f true) {m : Nat} (l : m ≤ d)
    (r : Fin m → Fin w.n) (x : Fin m → F.Value a) :
    Der K F.interp d (w.add l r x) b (fun i => f (r i) (x i)) true := by
  cases p with
  | lam e => exact e l r x

theorem through (k : NoFork t) (a : Ty) : Through t a := by
  suffices ∀ n, ∀ b : Ty, b.order ≤ n → Through t b from
    this _ a (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro b hb
    cases b <;> simp [Ty.order] at hb
  | succ n ih =>
    intro b hb x v c H p
    let J := fun a : Ty => a.order ≤ n+1
    have s : Step t J := by
      intro l r u
      change max (l.order+1) r.order ≤ n+1 at u
      exact ⟨by unfold J; omega,by unfold J; omega,ih l (by omega)⟩
    have z := open_fn p t.w.small (fun _ => (0 : Fin 1)) x
    refine (along k s z id ?_ ?_).2 _ _ (root F K h G)
    · intro a y u
      cases u with
      | old e =>
        obtain ⟨i,rfl⟩ := e
        exact fixed t (probe _ _ _ _ i)
      | fresh => exact v
    · intro a y u
      cases u with
      | old e =>
        obtain ⟨i,rfl⟩ := e
        exact Or.inr (symbol _ _ _)
      | fresh => exact Or.inl ⟨hb,c⟩

theorem lift (k : NoFork t) {v : Fin t.w.n → F.Value a}
    (p : Avail t a v) (g : ∀ {b x}, t.w.given b x → Common t b x) :
    Common t a v := by
  have s : Step t (fun _ => True) := fun _ => ⟨trivial,trivial,through k _⟩
  refine (along k (J := fun _ => True) (@s) p id ?_ (fun e => .inl ⟨trivial,g e⟩)).1 trivial
  intro b x e
  exact (reflect_reify K F.interp d b).2 t.w _ ((reflect_reify K F.interp d b).1 t.w _ (.var e))

def Witness (t : Test F K h G) :=
  ∃ a x, t.w.given a x ∧ ∃ q, Valid F K h a q ∧
    ∃ c, Down F K h G (.atom a.result) (CallCode.slot F a q) c ∧
      (∀ i, t.keep i → ask F a (x i) q = some c) ∧ ask F a (x t.neg) q ≠ some c

theorem loss (k : NoFork t) {v : Fin t.w.n → F.Value G.out}
    (p : Avail t G.out v) (ok : ∀ i, t.keep i → Hit F G (v i))
    (miss : ¬ Hit F G (v t.neg)) : Witness t := by
  apply Classical.byContradiction
  intro no
  apply miss
  apply quote (lift k p ?_) G.pos G.code (root F K h G) ok
  intro a x u q w c r good
  exact Classical.byContradiction fun bad => no ⟨a,x,u,q,w,c,r,good,bad⟩

end Matching.Fork
