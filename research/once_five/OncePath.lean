import OncePoint

/-! Follow level zero through the normalized input. A spine headed by
the unknown collects exactly one tuple. Every enclosing head is neutral. -/
namespace Matching.OnceFive
open Interpolation
open Visibility (heads)

def count : Code → Nat
  | .var i => if i = 0 then 1 else 0
  | .con _ => 0
  | .lam t => count t
  | .app _ f t => count f + count t

abbrev Plug (T : Ty) (Γ Δ : Ctx) := Tm [] T → Sub Γ Δ

inductive Pending (Δ : Ctx) : (T a : Ty) → (Tm [] T → Tm Δ a) → Prop where
  | tuple {Γ : Ctx} {a : Ty} (A : Sub Γ Δ) (u : ∀ {b} (i : Var Γ b), Uses [] (A i)) :
      Pending Δ (domains Γ a) a (fun x => feed A (sub empty x))

variable {Γ Δ Ξ : Ctx} {a b T : Ty} {i j H : Nat} {P : Problem}

def Valid (r : Plug T Γ Δ) :=
  ∀ {a} (i : Var Γ a),
    (i.level = 0 → Pending Δ T a (fun x => r x i)) ∧
    (i.level ≠ 0 → ∃ y : Var Δ a, ∀ x, r x i = .var y)

def lift (r : Plug T Γ Δ) : Plug T (a :: Γ) (a :: Δ) := fun x => slift (r x)

theorem used (t : Tm Γ a) (u : Uses [] t) (ρ : Ren Γ Δ) : Uses [] (ren ρ t) :=
  (Ground.ren_shape t ρ u).1

theorem renFeed (A : Sub Γ Δ) (ρ : Ren Δ Ξ) (x : Tm [] (domains Γ a)) :
    ren ρ (feed A (sub empty x)) = feed (fun i => ren ρ (A i)) (sub empty x) := by
  induction Γ generalizing a with
  | nil =>
    change ren ρ (sub empty x) = sub empty x
    rw [ren_sub]
    exact congrArg (fun (σ : Sub [] Ξ) => sub σ x) (empty_unique _ _)
  | cons b Γ ih =>
    exact congrArg (fun f : Tm Ξ (b ⇒ a) => f.app (ren ρ (A .vz)))
      (ih (a := b ⇒ a) (fun i => A (.vs i)) x)

theorem pendingRen {f : Tm [] T → Tm Δ a} (h : Pending Δ T a f)
    (ρ : Ren Δ Ξ) : Pending Ξ T a (fun x => ren ρ (f x)) := by
  cases h with
  | tuple A u =>
    simp only [renFeed]
    exact .tuple _ (fun i => used _ (u i) ρ)

theorem validLift {r : Plug T Γ Δ} (h : Valid r) (w : 0 < Γ.length) :
    Valid (lift (a := a) r) := by
  intro b i
  cases i with
  | vz => exact ⟨fun e => False.elim ((Nat.ne_of_gt w) e),fun _ => ⟨.vz,fun _ => rfl⟩⟩
  | vs i =>
    refine ⟨fun e => pendingRen ((h i).1 e) shift,?_⟩
    intro ne
    obtain ⟨y,q⟩ := (h i).2 ne
    exact ⟨.vs y,fun x => congrArg (ren shift) (q x)⟩

def Read (t : Tm Δ a) (s : Spine) := eval rigid reflectVars t = (bridge a).up s

theorem readApp {f : Tm Δ (a ⇒ b)} {s : Spine} (r : Read f s) (v : Tm Δ a) :
    Read (.app f v) (fun k => .app a (s k) ((bridge a).down (eval rigid reflectVars v) k)) := by
  unfold Read at *
  rw [eval,r]
  rfl

theorem idle (t : Tm Γ a) (u : Uses [] t) (e : count (code t) = 0)
    {r : Plug T Γ Δ} (h : Valid r) (w : 0 < Γ.length) :
    ∃ v : Tm Δ a, Uses [] v ∧ (∀ x, sub (r x) t = v) ∧ (Head t → ∃ s, Read v s) := by
  induction t generalizing Δ with
  | var i =>
    have k : i.level ≠ 0 := by simpa [code,count] using e
    obtain ⟨y,p⟩ := (h i).2 k
    exact ⟨.var y,trivial,p,fun _ => ⟨fun _ => .var y.level,rfl⟩⟩
  | con i => exact ⟨.con i,u,fun _ => rfl,fun _ => ⟨fun _ => .con i,rfl⟩⟩
  | app f s l g =>
    rw [code,count] at e
    obtain ⟨v,k,q,b⟩ := l u.1 (by omega) h w
    obtain ⟨y,p,j,_⟩ := g u.2 (by omega) h w
    refine ⟨.app v y,⟨k,p⟩,fun x => by rw [sub,q x,j x],?_⟩
    intro z
    cases z with
    | app hf _ =>
      obtain ⟨_,d⟩ := b hf
      exact ⟨_,readApp d _⟩
  | lam t ih =>
    obtain ⟨v,k,q,_⟩ := ih u e (validLift h w) (Nat.zero_lt_succ _)
    exact ⟨.lam v,k,fun x => congrArg Tm.lam (q x),by intro l; cases l⟩

def Preserve (P : Problem) (j H : Nat) (x : Tm [] T) (f : Tm [] T → Code) :=
  heads (f x) ≤ H → ∃ y : Tm [] T, Can P j y ∧ f y = f x

def Full (P : Problem) (j H : Nat) (x : Tm [] T) (f : Tm [] T → Tm Δ a) :=
  Preserve P j H x (fun y => nf (f y))

def Prefix (P : Problem) (j H : Nat) (x : Tm [] T) (f : Tm [] T → Tm Δ a) :=
  Pending Δ T a f ∨
    ∃ s : Tm [] T → Spine, (∀ y, Read (f y) (s y)) ∧
      Preserve P j H x (fun y => s y Δ.length)

theorem finishCall (z : Stable P (budget P H) j) (m : T ∈ P.palette) (o : T.order ≤ 5)
    {x : Tm [] T} (l : Long x) (u : Uses [] x)
    {f : Tm [] T → Tm Δ (.atom i)} (p : Prefix P j H x f) : Full P j H x f := by
  rcases p with h|⟨s,r,w⟩
  · cases h with
    | tuple A q => exact point z m o A q x l u
  · have e : (fun y => nf (f y)) = (fun y => s y Δ.length) := by
      funext y
      exact congrFun (r y : eval rigid reflectVars (f y) = s y) _
    unfold Full
    rw [e]
    exact w

theorem nextArg {f : Tm [] T → Tm Δ (a ⇒ b)} {x : Tm [] T}
    (p : Prefix P j H x f) (v : Tm Δ a) (u : Uses [] v) :
    Prefix P j H x (fun y => .app (f y) v) := by
  rcases p with h|⟨s,r,w⟩
  · cases h with
    | tuple A q =>
      left
      apply Pending.tuple (push v A)
      intro a i
      cases i with
      | vz => exact u
      | vs i => exact q i
  · refine .inr ⟨_,fun y => readApp (r y) v,?_⟩
    intro e
    obtain ⟨y,c,h⟩ := w (Nat.le_trans (Nat.le_add_right _ _) e)
    exact ⟨y,c,congrArg (fun b => Code.app a b (nf v)) h⟩

theorem inArg {g : Tm [] T → Tm Δ a} {x : Tm [] T}
    (p : Full P j H x g) {f : Tm Δ (a ⇒ b)} {s : Spine} (r : Read f s) :
    Prefix P j H x (fun y => .app f (g y)) := by
  refine .inr ⟨_,fun y => readApp r (g y),?_⟩
  intro e
  obtain ⟨y,c,h⟩ := p (Nat.le_trans (Nat.le_add_left _ _) e)
  exact ⟨y,c,congrArg (Code.app a (s Δ.length)) h⟩

theorem lambdaCode (t : Tm (a :: Γ) b) : nf (.lam t) = .lam (nf t) := by
  have e : @extend Γ a Tree ((bridge a).up (fun _ => .var Γ.length)) reflectVars =
      @reflectVars (a :: Γ) := by funext _ x; cases x <;> rfl
  unfold nf
  change Code.lam ((bridge b).down
    (eval rigid (extend ((bridge a).up (fun _ => .var Γ.length)) reflectVars) t)
    (Γ.length + 1)) = _
  rw [e]; rfl

theorem follow (z : Stable P (budget P H) j) (m : T ∈ P.palette) (o : T.order ≤ 5)
    {x : Tm [] T} (l : Long x) (u : Uses [] x) (t : Tm Γ a)
    (g : Uses [] t) (e : count (code t) = 1) {r : Plug T Γ Δ} (h : Valid r) (w : 0 < Γ.length) :
    (Long t → Full P j H x (fun y => sub (r y) t)) ∧
    (Head t → Prefix P j H x (fun y => sub (r y) t)) := by
  induction t generalizing Δ with
  | var i =>
    have k : i.level = 0 := by simpa [code,count] using e
    have p : Prefix P j H x (fun y => sub (r y) (.var i)) := .inl ((h i).1 k)
    exact ⟨by intro v; cases v; exact finishCall z m o l u p,fun _ => p⟩
  | con => cases e
  | lam t ih =>
    refine ⟨?_,by intro v; cases v⟩
    intro v
    cases v with
    | lam v =>
      have p := (ih g e (validLift h w) (Nat.zero_lt_succ _)).1 v
      intro b
      simp only [sub,lambdaCode,heads] at b
      obtain ⟨y,c,k⟩ := p b
      exact ⟨y,c,by simp only [sub,lambdaCode]; exact congrArg Code.lam k⟩
  | @app Γ a b f s left right =>
    have p (v : Head (.app f s)) : Prefix P j H x (fun y => sub (r y) (.app f s)) := by
      cases v with
      | app hf hs =>
        rw [code,count] at e
        simp only [sub]
        by_cases ef : count (code f) = 1
        · obtain ⟨v,c,d,_⟩ := idle s g.2 (by omega) h w
          simp only [d]
          exact nextArg ((left g.1 ef h w).2 hf) v c
        · obtain ⟨v,_,d,k⟩ := idle f g.1 (by omega) h w
          obtain ⟨_,a⟩ := k hf
          simp only [d]
          exact inArg ((right g.2 (by omega) h w).1 hs) a
    exact ⟨by intro v; cases v with | base hv => exact finishCall z m o l u (p hv),p⟩

end Matching.OnceFive
