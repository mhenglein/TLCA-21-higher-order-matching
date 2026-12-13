import Search

/-! Stirling's long manuscript, Proposition 5. We leave non-atomic result
types intact, so no fresh rigid symbol can leak into a witness. -/
namespace Matching.Interpolation

variable {Γ Δ Ξ : Ctx} {a b : Ty}

/-- Abstract in stack order. The outermost argument is the oldest variable. -/
def domains : Ctx → Ty → Ty
  | [], b => b
  | a :: Γ, b => domains Γ (a ⇒ b)

def close : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm [] (domains Γ a)
  | [], _, t => t
  | a :: Γ, b, t => @close Γ (a ⇒ b) (.lam t)

def feed : {Γ Δ : Ctx} → {a : Ty} → Sub Γ Δ → Tm Δ (domains Γ a) → Tm Δ a
  | [], _, _, _, t => t
  | _ :: _, _, _, σ, t => .app (feed (fun i => σ (.vs i)) t) (σ .vz)

theorem feed_sub (σ : Sub Γ Δ) (τ : Sub Δ Ξ) (t : Tm Δ (domains Γ a)) :
    sub τ (feed σ t) = feed (fun x => sub τ (σ x)) (sub τ t) := by
  induction Γ generalizing a with
  | nil => rfl
  | cons b Γ ih =>
    exact congrArg (fun f : Tm Ξ (b ⇒ a) => Tm.app f (sub τ (σ .vz)))
      (ih (a := b ⇒ a) (fun i => σ (.vs i)) t)

theorem feed_close (t : Tm Γ a) (σ : Sub Γ []) :
    Conv (feed σ (close t)) (sub σ t) := by
  induction Γ generalizing a with
  | nil =>
    rw [empty_unique σ vars, sub_id]
    exact .refl _
  | cons b Γ ih =>
    let τ : Sub Γ [] := fun i => σ (.vs i)
    have step := Conv.app (ih (.lam t) τ) (Conv.refl (σ .vz))
    have beta := Conv.beta (sub (slift τ) t) (σ .vz)
    have h : sub (single (σ .vz)) (sub (slift τ) t) = sub σ t := by
      rw [sub_sub]
      congr 1
      funext _ i
      cases i with
      | vz => rfl
      | vs i =>
        rw [slift,sub_ren]
        exact sub_id (τ i)
    rw [h] at beta
    exact step.trans beta

def pack (a : Ty) (σ : Sub Γ []) : Tm [] (domains Γ a ⇒ a) :=
  .lam (feed (fun x => ren shift (σ x)) (.var .vz))

theorem unpack (t : Tm Γ a) (σ : Sub Γ []) :
    Conv (.app (pack a σ) (close t)) (sub σ t) := by
  unfold pack
  apply (Conv.beta _ _).trans
  rw [feed_sub]
  have h : (fun {b} (x : Var Γ b) =>
      sub (single (close t)) (ren shift (σ x))) = @σ := by
    funext _ i
    rw [sub_ren]
    exact sub_id (σ i)
  rw [h]
  exact feed_close t σ

def Canonical (Γ : Ctx) (a : Ty) (t : Tm [] (domains Γ a ⇒ a)) :=
  ∃ σ : Sub Γ [], t = pack a σ ∧ ∀ {b} (x : Var Γ b), Long (σ x)

def Interpolates (P : Problem) (t : Tm [] (domains P.unknowns P.result ⇒ P.result)) :=
  Conv (.app t (close P.lhs)) P.rhs

theorem canonical_iff (P : Problem) :
    Solvable P ↔ ∃ t, Canonical P.unknowns P.result t ∧ Interpolates P t := by
  constructor
  · intro h
    obtain ⟨n,p⟩ := (eventually P).mp h
    obtain ⟨σ,e,g⟩ := search_iff.mp p
    exact ⟨pack _ σ,⟨σ,rfl,fun i => (g i).1⟩,(unpack P.lhs σ).trans e⟩
  · rintro ⟨_,⟨σ,rfl,_⟩,h⟩
    exact ⟨σ,(unpack P.lhs σ).symm.trans h⟩

/-- With the shape restriction removed, ignoring the closed input always works. -/
theorem ignoring (P : Problem) : ∃ t, Interpolates P t := by
  refine ⟨.lam (ren shift P.rhs),?_⟩
  unfold Interpolates
  apply (Conv.beta _ _).trans
  rw [sub_ren, empty_unique (fun x => single (close P.lhs) (shift x)) vars, sub_id]
  exact .refl _

end Matching.Interpolation
