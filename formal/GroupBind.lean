import GroupExpr

/-! Abstraction of local variables by the three ordinary combinators.
Holes stay free. -/
namespace Matching.Group

variable {P : Arena} {I : Type} {a b : Ty} {Γ : Ctx}

def ident (a : Ty) : Tm [] (a ⇒ a) := .lam (.var .vz)

def konst (a b : Ty) : Tm [] (b ⇒ a ⇒ b) := .lam (.lam (.var (.vs .vz)))

def feed (a b c : Ty) : Tm [] ((a ⇒ b ⇒ c) ⇒ (a ⇒ b) ⇒ a ⇒ c) :=
  .lam (.lam (.lam (.app (.app (.var (.vs (.vs .vz))) (.var .vz))
    (.app (.var (.vs .vz)) (.var .vz)))))

def Expr.keep (u : Expr P I Γ b) : Expr P I Γ (a ⇒ b) :=
  .app (.atom (konst a b) trivial) u

def Expr.bind : {b : Ty} → Expr P I (a :: Γ) b → Expr P I Γ (a ⇒ b)
  | _, .hole j => keep (.hole j)
  | _, .localVar .vz => .atom (ident a) trivial
  | _, .localVar (.vs j) => keep (.localVar j)
  | _, .atom u p => keep (.atom u p)
  | _, .app f x => .app (.app (.atom (feed a _ _) (by exact ⟨⟨trivial,trivial⟩,trivial,trivial⟩))
      f.bind) x.bind

theorem Expr.bound (u : Expr P I (a :: Γ) b) (s : Tape P I) (x : D P a) (e : Env P Γ) :
    ap (u.bind.run s e) x = u.run s (put x e) := by
  induction u with
  | hole | atom => rfl
  | localVar j => cases j <;> rfl
  | app f t l r =>
    change ap (ap (f.bind.run s e) x) (ap (t.bind.run s e) x) =
      ap (f.run s (put x e)) (t.run s (put x e))
    rw [l,r]

def stack : Ty → Ctx
  | .atom _ => []
  | .arr a b => a :: stack b

def out : (a : Ty) → D P a → Env P (stack a) → D P (.atom a.result)
  | .atom _, x, _ => x
  | .arr _ b, f, e => out b (ap f (e .vz)) (rest e)

theorem observe (r : Obs P) {x y : D P a} :
    Le r x y ↔ (a.result = P.i → ∀ e, Hit r (out a x e) → Hit r (out a y e)) := by
  induction a with
  | atom =>
    constructor
    · exact fun p h _ => ground.mp p h
    · exact fun p => ground.mpr (fun h => p h (nil P))
  | arr a b _ ih =>
    constructor
    · intro p h e
      exact ih.mp (apply_le p (refl r (e .vz))) h (rest e)
    · intro p
      apply promote
      intro z
      exact ih.mpr (fun h e => p h (put z e))

variable {Δ Θ : Ctx}

def Expr.rename (ρ : Ren Γ Δ) : {a : Ty} → Expr P I Γ a → Expr P I Δ a
  | _, .hole j => .hole j
  | _, .localVar j => .localVar (ρ j)
  | _, .atom u p => .atom u p
  | _, .app f t => .app (f.rename ρ) (t.rename ρ)

theorem Expr.renamed (u : Expr P I Γ a) (ρ : Ren Γ Δ) (s : Tape P I) (e : Env P Δ) :
    (u.rename ρ).run s e = u.run s (fun j => e (ρ j)) := by
  induction u with
  | app _ _ l r => simp only [rename,run,l,r]
  | _ => rfl

def take (e : Env P Γ) (d : Env P Δ) : Var Γ b ⊕ Var Δ b → D P b
  | .inl i => e i
  | .inr i => d i

def change : Var (a :: Γ) b ⊕ Var Δ b → Var Γ b ⊕ Var (a :: Δ) b
  | .inl .vz => .inr .vz
  | .inl (.vs j) => .inl j
  | .inr j => .inr (.vs j)

theorem Expr.collect (a : Ty) (u : Expr P I Θ (.atom a.result))
    (ρ : ∀ {b}, Var Θ b → Var (stack a) b ⊕ Var Δ b) :
    ∃ g : Expr P I Δ a, ∀ s d e, out a (g.run s d) e = u.run s (fun j => take e d (ρ j)) := by
  induction a generalizing Δ with
  | atom i =>
    let f : Ren Θ Δ := fun j => match ρ j with
      | .inl k => nomatch k
      | .inr k => k
    refine ⟨u.rename f,?_⟩
    intro s d e
    erw [out,renamed]
    apply congrArg (fun v : Env P Θ => u.run s v)
    funext _ j
    unfold f
    cases ρ j with
    | inl k => cases k
    | inr k => rfl
  | arr a b _ ih =>
    obtain ⟨v,z⟩ := ih (Δ := a :: Δ) u (fun j => change (ρ j))
    refine ⟨v.bind,?_⟩
    intro s d e
    rw [out,bound,z]
    apply congrArg (fun w : Env P Θ => u.run s w)
    funext _ j
    cases ρ j with
    | inl k => cases k <;> rfl
    | inr k => rfl

theorem Expr.close (u : Expr P I (stack a) (.atom a.result)) :
    ∃ g : Expr P I [] a, ∀ s e, out a (g.closed s) e = u.run s e := by
  obtain ⟨g,p⟩ := u.collect a (Δ := []) (fun j => .inl j)
  exact ⟨g,fun s e => p s (nil P) e⟩

end Matching.Group
