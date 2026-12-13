import CellTests

/-! Rebuild an observation as a tree of cells. The restriction step
    is used once per argument of the neutral head. -/
namespace Matching.Cellular
open Live Ground

variable {Γ : Ctx} {a b : Ty} {i n : Nat}

def Reach (i : Nat) (Γ : Ctx) (b : Ty) (t : Env Γ → V b) :=
  ∀ F : Env Γ → V b → Bool,
    (∀ e u v, Real b u → Real b v → Le i b u v → Imp (F e u) (F e v)) →
    Gen i Γ (fun e => F e (zero b)) →
    (∀ {a} (x : Var Γ a), cap b ≤ cap a → ∀ f : Family Γ [a] b,
      Local i Γ [a] b (cap a) false f → Gen i Γ (fun e => F e (f e (add (e x) nil)))) →
    Gen i Γ (fun e => F e (t e))

theorem probe (t : Env Γ → V a) (r : ∀ e, Real a (t e)) (p : Ready i a t)
    (F : Env Γ → V a → Bool)
    (inc : ∀ e u v, Real a u → Real a v → Le i a u v → Imp (F e u) (F e v))
    (h : ∀ v : Family Γ [] a,
      Local i Γ [] a (cap a) true v → Gen i Γ (fun e => F e (v e nil))) :
    Gen i Γ (fun e => F e (t e)) := by
  have s : Split Γ [] Γ (fun e _ => e) := fun x => Or.inl ⟨x,fun _ _ => rfl⟩
  exact restrict a t r p s (fun x => nomatch x) (Nat.le_refl _)
    (fun e u => F e (u nil)) (fun e u v g k m => inc e _ _ (g nil) (k nil) (m nil)) h

theorem Reach.ap {f : Env Γ → V (a ⇒ b)} (hf : Reach i Γ (a ⇒ b) f)
    {t : Env Γ → V a} (p : Ready i a t) (r : ∀ e, Real a (t e)) :
    Reach i Γ b (fun e => f e (t e)) := by
  intro F inc z ok
  refine hf (fun e g => F e (g (t e))) ?_ z ?_
  · exact fun e u v p q h => inc e _ _ (p.ap (r e)) (q.ap (r e))
      (h ⟨_,r e⟩ ⟨_,r e⟩ ((r e).self i))
  · intro c x le g h
    simp only [cap] at le
    refine probe t r p (fun e u => F e (g e (add (e x) nil) u)) ?_ ?_
    · intro e u v su sv m
      have y := h.real e (add (e x) nil)
      exact inc e _ _ (y.ap su) (y.ap sv) (y.self i ⟨_,su⟩ ⟨_,sv⟩ m)
    · intro v k
      exact ok x (by omega) _ (h.ap (inject (k.larger (by omega))))

theorem ready (t : Tm Γ a) :
    (Long t → Ready i a (run t)) ∧ (Head t → Reach i Γ a (run t)) := by
  have finish {Γ : Ctx} {j : Nat} {s : Env Γ → V (.atom j)}
      (r : Reach i Γ (.atom j) s) : Ready i (.atom j) s := by
    intro e
    subst j
    exact r (fun _ b => b) (fun _ _ _ _ _ l => l rfl) .dark
      (fun x _ _ h => output x h)
  induction t with
  | var x =>
    have e : Reach i _ _ (run (.var x)) :=
      fun _ _ _ h => h x (Nat.le_refl _) _ (head _ _)
    exact ⟨by intro h; cases h; exact finish e,fun _ => e⟩
  | @con Γ a j =>
    have e : Reach i Γ a (run (.con j)) := fun _ _ z _ => z
    exact ⟨by intro h; cases h; exact finish e,fun _ => e⟩
  | @lam a Γ b t ih =>
    refine ⟨?_,by intro h; cases h⟩
    intro h
    cases h with
    | lam l =>
      have eq : (fun d : Env (a :: Γ) => run (.lam t) (tail d) (d .vz).val) = run t := by
        funext d
        rw [run_lam,split d]
      rw [Ready,eq]
      exact ih.1 l
  | @app Γ a b g u l r =>
    have aux (h : Head (.app g u)) : Reach i Γ b (run (.app g u)) := by
      cases h with
      | app y z => exact (l.2 y).ap (r.1 z) (run_real _)
    exact ⟨by intro h; cases h with | base m => exact finish (aux m),aux⟩

def space (Γ : Ctx) (a : Ty) (n : Nat) :=
  (higher Γ).length + cap a ≤ n ∧
    ∀ {b}, Var Γ b → (higher Γ).length + cap b + a.arity ≤ n

theorem make (a : Ty) (t : Env Γ → V a) (p : Ready i a t)
    (s : space Γ a n) :
    ∃ u : Tm Γ a, Long u ∧ narrow n u = true ∧ ∀ e, Le i a (t e) (run u e) := by
  induction a generalizing Γ with
  | atom j =>
    by_cases h : j = i
    · subst j
      obtain ⟨u,l,w,e⟩ := realize (p rfl) (n := n) (fun x => s.2 x)
      exact ⟨u,l,w,fun d _ h => (e d).trans h⟩
    · exact ⟨.con 0,.base (.con _),rfl,fun _ => ignored h⟩
  | arr a b _ ih =>
    have le : space (a :: Γ) b n := by
      obtain ⟨v,m⟩ := s
      rw [cap] at v
      have cost : charge a ≤ 1 := by cases a <;> simp [charge]
      rw [space,higher_cons]
      constructor
      · omega
      intro c x
      cases x with
      | vz => omega
      | vs x => have y := m x; rw [Ty.arity] at y; omega
    obtain ⟨u,l,w,m⟩ := ih _ p le
    refine ⟨.lam u,.lam l,(Bool.and_eq_true _ _).mpr
      ⟨within _ (Nat.le_trans (Nat.le_add_right _ _) s.1),w⟩,fun d => ?_⟩
    apply promote (run_real _ _)
    intro x
    rw [run_lam]
    exact m (add x d)

theorem representative (t : Tm [] a) (l : Long t) (i : Nat) (d : cap a ≤ n) :
    ∃ u : Tm [] a, Long u ∧ narrow n u = true ∧ ∀ e, Le i a (run t e) (run u e) :=
  make a _ ((ready t).1 l) ⟨by simpa [higher] using d,fun x => nomatch x⟩

end Matching.Cellular
