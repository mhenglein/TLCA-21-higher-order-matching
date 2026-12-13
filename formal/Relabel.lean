import Search

/-! Replace each typed rigid symbol by any closed term of the same type.
    A solution always maps to a solution of the transformed problem. -/
namespace Matching.Relabel

abbrev Image := (a : Ty) → Nat → Tm [] a
variable {Γ Δ : Ctx} {a b : Ty} (F : Image)

def map : {Γ : Ctx} → {a : Ty} → Tm Γ a → Tm Γ a
  | _, _, .var x => .var x
  | _, a, .con r => sub empty (F a r)
  | _, _, .app f s => .app (map f) (map s)
  | _, _, .lam t => .lam (map t)

theorem ren_closed (t : Tm [] a) (ρ : Ren Γ Δ) :
    ren ρ (sub empty t) = sub empty t := by
  rw [ren_sub,empty_unique (fun x => ren ρ (empty x)) empty]

theorem sub_closed (t : Tm [] a) (σ : Sub Γ Δ) :
    sub σ (sub empty t) = sub empty t := by
  rw [sub_sub,empty_unique (fun x => sub σ (empty x)) empty]

theorem rename (t : Tm Γ a) (ρ : Ren Γ Δ) :
    map F (ren ρ t) = ren ρ (map F t) := by
  induction t generalizing Δ with
  | var => rfl
  | con => exact (ren_closed _ _).symm
  | app _ _ l r => simp only [ren,map,l,r]
  | lam _ h => exact congrArg Tm.lam (h _)

theorem replace (t : Tm Γ a) (σ : Sub Γ Δ) :
    map F (sub σ t) = sub (fun x => map F (σ x)) (map F t) := by
  induction t generalizing Δ with
  | var => rfl
  | con => exact (sub_closed _ _).symm
  | app _ _ l r => simp only [sub,map,l,r]
  | lam _ h =>
    simp only [map,sub,h]
    congr 2
    funext _ x
    cases x with
    | vz => rfl
    | vs => exact rename _ _ _

theorem respects {s t : Tm Γ a} (h : Conv s t) : Conv (map F s) (map F t) := by
  induction h with
  | refl => exact .refl _
  | symm _ u => exact u.symm
  | trans _ _ u v => exact u.trans v
  | app _ _ u v => exact .app u v
  | lam _ u => exact .lam u
  | beta t s =>
    rw [replace]
    have e : (fun {a} (x : Var _ a) => map F (single s x)) =
        @single _ _ (map F s) := by
      funext _ x
      cases x <;> rfl
    rw [e]
    exact .beta _ _
  | eta => simp only [map,rename]; exact .eta _
  | rename ρ _ u => rw [rename,rename]; exact u.rename ρ
  | subst σ _ u => rw [replace,replace]; exact u.subst _

def act (P : Problem) : Problem :=
  ⟨P.unknowns,P.result,map F P.lhs,map F P.rhs⟩

theorem forward {P : Problem} (s : Solvable P) : Solvable (act F P) := by
  obtain ⟨σ,h⟩ := s
  have e := respects F h
  rw [replace] at e
  exact ⟨_,e⟩

end Matching.Relabel
