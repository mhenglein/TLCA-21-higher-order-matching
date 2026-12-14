import LoftRankTypes

namespace Matching.Loft.Rank

open Side (initial literal Select)

structure Scope (A : Sig) (R : Nat) (Γ : Ctx) : Prop where
  names : ∀ a ∈ Γ, a.order ≤ R ∧ check true a = true
  symbols : ∀ a j, Allowed A a j → a.order ≤ R ∧ arguments a = true

variable {Γ : Ctx} {A : Sig} {R : Nat} {a b : Ty} {t : Tm Γ b} {x : Tm Γ a}

theorem Scope.fresh (p : Scope A R Γ) (h : a.order ≤ R) (g : check true a = true) :
    Scope A R (a :: Γ) :=
  ⟨fun _ m => (List.mem_cons.mp m).elim (fun e => e.symm ▸ And.intro h g) (p.names _),p.symbols⟩

theorem Scope.head (p : Scope A R Γ) (l : Head t) (v : Uses A t) :
    (initial t).order ≤ R ∧ arguments b = true := by
  induction t with
  | var j =>
    obtain ⟨h,e⟩ := p.names _ j.mem
    exact ⟨h,arguments_of_head e⟩
  | con j => exact p.symbols _ _ v
  | lam => cases l
  | app _ _ ih _ =>
    obtain ⟨h,y⟩ := ih p (Visit.parts (q := false) l).1 v.1
    exact ⟨h,((Bool.and_eq_true _ _).mp y).2⟩

theorem Scope.argument (h : Scope A R Γ) (p : Select x t) (l : Head t) (v : Uses A t) :
    check false a = true := by
  induction p with
  | right => exact ((Bool.and_eq_true _ _).mp (h.head (Visit.parts (q := false) l).1 v.1).2).1
  | left _ _ ih => exact ih (Visit.parts (q := false) l).1 v.1

/-- A high variable gives only two possible head prefixes. -/
inductive High : {a : Ty} → Tm Γ a → Prop
  | bare {a : Ty} (j : Var Γ a) : top a = true → High (.var j)
  | used {a : Ty} {i k : Nat} (j : Var Γ (a ⇒ .atom i)) (x : Tm Γ a) :
      Slots i a k → gate a = true → High (.app (.var j) x)

theorem Scope.high (p : Scope A R Γ) (l : Head t) (r : 3 < (initial t).order)
    (h : literal t ≠ true) : High t := by
  induction t with
  | var j => exact .bare j (checked (p.names _ j.mem).2 r)
  | con => exact False.elim (h rfl)
  | lam => cases l
  | @app Γ a b f x ih _ =>
    have k := ih p (Visit.parts (q := false) l).1 r h
    cases k with
    | bare j q =>
      cases b with
      | arr => cases q
      | atom i =>
        obtain ⟨u,v⟩ := (Bool.and_eq_true _ _).mp q
        obtain ⟨_,⟨s⟩⟩ := slots_iff.mp u
        exact .used j x s v

end Matching.Loft.Rank
