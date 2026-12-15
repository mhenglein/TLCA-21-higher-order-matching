import Switch

/-! Exact first-order enumeration for the atom-source test. When
    an argument has higher order we use the general terminal decision. -/
namespace Matching.Probe
open Switch Cellular
variable {Γ : Ctx} {a b : Ty} {i : Nat}

def GroundOnly (Γ : Ctx) := ∀ {a}, Var Γ a → a.order ≤ 1

theorem neutral {t : Tm Γ a} (h : Head t) (g : GroundOnly Γ)
    (e : Assignment Bits Γ) (s : 1 < a.order) : eval off e t = zero a := by
  induction t with
  | var x => exact False.elim (Nat.not_lt.mpr (g x) s)
  | con => rfl
  | lam => cases h
  | @app Γ d b f u ih _ =>
    cases h with
    | app m _ =>
      have p : 1 < (d ⇒ b).order :=
        Nat.lt_of_lt_of_le s (Nat.le_max_right _ _)
      rw [eval,ih m g e p]; rfl

theorem small {t : Tm Γ a} (l : Long t) (g : GroundOnly Γ) (d : a.order ≤ 2) :
    ∃ v ∈ gen [] (a.arity + 1) Γ a, ∀ e : Assignment Bits Γ, eval off e v = eval off e t := by
  induction a generalizing Γ with
  | atom j =>
    cases l with
    | base h =>
      cases h with
      | var x =>
        exact ⟨.var x,gen_iff.mpr ⟨.base (.var _),trivial,Nat.le_refl _⟩,fun _ => rfl⟩
      | con _ =>
        exact ⟨.con 0,gen_iff.mpr ⟨.base (.con _),Or.inr ⟨j,rfl,rfl⟩,Nat.le_refl _⟩,fun _ => rfl⟩
      | @app _ u _ f v m _ =>
        refine ⟨.con 0,gen_iff.mpr ⟨.base (.con _),Or.inr ⟨j,rfl,rfl⟩,Nat.le_refl _⟩,?_⟩
        intro e
        have p : 1 < (u ⇒ .atom j).order :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_of_le u.pos) (Nat.le_max_left _ _)
        rw [eval,eval,neutral m g e p]; rfl
  | arr a b _ ih =>
    cases l with
    | lam l =>
      obtain ⟨p,q⟩ := Nat.max_le.mp d
      have h : GroundOnly (a :: Γ) := by
        intro c j
        cases j with
        | vz => exact Nat.le_of_succ_le_succ p
        | vs j => exact g j
      obtain ⟨v,m,e⟩ := ih l h q
      refine ⟨.lam v,List.mem_map.mpr ⟨_,m,rfl⟩,fun w => ?_⟩
      exact funext fun u => e (extend u w)

def menu (a : Ty) := gen [] (a.arity+1) [] a

theorem represent (t : Tm [] a) (p : a.order ≤ 2) :
    ∃ v ∈ menu a, run v nil = run t nil := by
  obtain ⟨u,h,l,_⟩ := normal_exists t
  obtain ⟨v,m,q⟩ := small l (fun x => nomatch x) p
  exact ⟨v,m,(q _).trans (h.semantic off _).symm⟩

theorem branch (t : Tm [] (.atom i ⇒ a ⇒ b)) (p : a.order ≤ 2) :
    Sensitive t ↔ ∃ v ∈ menu a, Sensitive (feed t v) := by
  constructor
  · intro h
    obtain ⟨u,l⟩ := reduce h
    obtain ⟨v,m,e⟩ := represent u p
    refine ⟨v,m,?_⟩
    unfold Sensitive at l ⊢
    rw [run_feed,run_feed,e]
    rw [run_feed,run_feed] at l
    exact l
  · rintro ⟨v,_,l⟩
    intro e
    unfold Sensitive at l
    rw [run_feed,run_feed] at l
    exact l (e (evalD v nil) (evalD v nil) ((run_real v nil).self i))

theorem atom (t : Tm [] (.atom i ⇒ .atom i)) :
    check t (ident _ []) = true ↔ Sensitive t := by
  rw [check_iff]
  refine ⟨fun h => ?_,identity⟩
  intro m
  have y := h.semantic off (raw nil)
  unfold run at m
  rw [y] at m
  exact Bool.false_ne_true (m rfl rfl)

def inverse (a : Ty) (t : Tm [] (.atom i ⇒ a)) : Bool :=
  match a with
  | .atom j =>
    if h : j = i then check (h ▸ t : Tm [] (.atom i ⇒ .atom i)) (ident _ []) else false
  | .arr d b =>
    if d.order ≤ 2 then (menu d).any fun v => inverse b (feed t v)
    else Cellular.solve (Factor.decoder t)

theorem correct (t : Tm [] (.atom i ⇒ a)) : inverse a t = true ↔ Sensitive t := by
  induction a with
  | atom j =>
    by_cases e : j = i
    · subst j
      simp only [inverse,↓reduceDIte]
      exact atom t
    · rw [inverse,dite_eq_right e]
      exact iff_of_false Bool.false_ne_true fun h => h (fun k => False.elim (e k))
  | arr d b _ ih =>
    by_cases p : d.order ≤ 2
    · rw [inverse,ite_eq_left p,List.any_eq_true,branch t p]
      simp only [ih]
    · rw [inverse,ite_eq_right p]
      exact (Cellular.leaf_decision rfl).trans (exact_decoder t)

theorem inverse_iff (t : Tm [] (.atom i ⇒ a)) :
    inverse a t = true ↔ Solvable (Factor.decoder t) :=
  (correct t).trans (exact_decoder t).symm

end Matching.Probe
