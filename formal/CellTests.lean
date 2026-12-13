import Stretch

/-! Transport a monotone test beneath lambdas. A function on real
    arguments need not have a defining term. Extend the test by taking
    its upward closure from the realizable functions. -/
namespace Matching.Cellular

variable {Γ Δ Θ : Ctx} {a b : Ty} {i k : Nat}

abbrev Slice (Δ : Ctx) (a : Ty) := Env Δ → V a
def Actual (f : Slice Δ a) := ∀ d, Real a (f d)

def Rising (i : Nat) (Δ : Ctx) (a : Ty) (F : Slice Δ a → Bool) :=
  ∀ u v, Actual u → Actual v → (∀ d, Le i a (u d) (v d)) → Imp (F u) (F v)

def Below (i : Nat) (u : Slice Δ (a ⇒ b)) (v : Slice (a :: Δ) b) :=
  ∀ d (x : D a), Le i b (u d x.val) (v (add x d))

theorem extension (F : Slice Δ (a ⇒ b) → Bool) (p : Rising i Δ (a ⇒ b) F) :
    ∃ G : Slice (a :: Δ) b → Bool, Rising i (a :: Δ) b G ∧
      ∀ (u : Slice Δ (a ⇒ b)) (v : Slice (a :: Δ) b), Actual u →
        (∀ d (x : D a), u d x.val = v (add x d)) → G v = F u := by
  classical
  let Q := fun v : Slice (a :: Δ) b =>
    ∃ u : Slice Δ (a ⇒ b), Actual u ∧ Below i u v ∧ F u = true
  refine ⟨fun v => decide (Q v),?_,?_⟩
  · intro v w _ _ h t
    obtain ⟨u,r,m,s⟩ := of_decide_eq_true t
    exact decide_eq_true ⟨u,r,fun d x => chain (m d x) (h _),s⟩
  · intro u v r eq
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro t
      obtain ⟨f,w,h,y⟩ := of_decide_eq_true t
      refine p f u w r (fun d => promote (r d) (fun x => ?_)) y
      rw [eq]
      exact h d x
    · intro t
      apply decide_eq_true
      refine ⟨u,r,fun d x => ?_,t⟩
      rw [← eq]
      exact ((r d).ap x.property).self i

def Ready (i : Nat) : {Γ : Ctx} → (a : Ty) → (Env Γ → V a) → Prop
  | Γ, .atom j, u => j = i → Gen i Γ u
  | Γ, .arr a b, f => Ready i (Γ := a :: Γ) b (fun d => f (tail d) (d .vz).val)

def Passes (i : Nat) (Γ Δ : Ctx) (a : Ty) (k : Nat) (u : Family Γ Δ a) :=
  ∀ F : Env Γ → Slice Δ a → Bool, (∀ e, Rising i Δ a (F e)) →
    (∀ v : Family Γ Δ a, Local i Γ Δ a k true v → Gen i Γ (fun e => F e (v e))) →
    Gen i Γ (fun e => F e (u e))

theorem extra (a : Ty) (h : Split Γ Δ Θ f) :
    Split Γ (a :: Δ) (a :: Θ) (fun e d => add (d .vz) (f e (tail d))) := by
  intro b x
  cases x with
  | vz => exact Or.inr ⟨.vz,fun _ _ => rfl⟩
  | vs x =>
    rcases h x with ⟨y,p⟩ | ⟨y,p⟩
    · exact Or.inl ⟨y,fun e d => p e (tail d)⟩
    · exact Or.inr ⟨.vs y,fun e d => p e (tail d)⟩

theorem restrict (a : Ty) (t : Env Θ → V a) (r : ∀ d, Real a (t d))
    (p : Ready i (Γ := Θ) a t) {f : Env Γ → Env Δ → Env Θ} (s : Split Γ Δ Θ f)
    (l : ∀ {c}, Var Δ c → cap c + a.arity ≤ k) (cost : cap a ≤ k) :
    Passes i Γ Δ a k (fun e d => t (f e d)) := by
  induction a generalizing Δ Θ k with
  | atom j =>
    intro F inc done
    have m (e : Env Γ) (u v : Slice Δ (.atom j)) (h : ∀ d, j = i → Imp (u d) (v d)) :
        Imp (F e u) (F e v) :=
      inc e _ _ (fun _ => .bit _ _) (fun _ => .bit _ _) h
    by_cases eq : j = i
    · subst j
      exact separate (p rfl) s (fun x => l x) F (fun e u v h => m e u v (fun d _ => h d)) done
    · have q (e : Env Γ) : F e (fun d => t (f e d)) = F e (fun _ => false) :=
        Bool.eq_iff_iff.mpr ⟨m e _ _ (fun _ h => False.elim (eq h)),
          m e _ _ (fun _ h => False.elim (eq h))⟩
      exact (congrArg (Gen i Γ) (funext q)).mpr (done _ (unused _ _ _ _ _))
  | arr a b _ ih =>
    intro F inc done
    cases k with
    | zero => simp [cap] at cost
    | succ k =>
      have ca : cap a + b.arity ≤ k := by simp only [cap] at cost; omega
      have cb : cap b ≤ k := by simp only [cap] at cost; omega
      have m : ∀ {c}, Var (a :: Δ) c → cap c + b.arity ≤ k := by
        intro c x
        cases x with
        | vz => exact ca
        | vs x => have hx := l x; rw [Ty.arity] at hx; omega
      obtain ⟨G,g⟩ := Classical.axiomOfChoice (fun e => extension (F e) (inc e))
      have eq (e : Env Γ) :
          G e (fun d => t (f e (tail d)) (d .vz).val) = F e (fun d => t (f e d)) :=
        (g e).2 _ _ (fun _ => r _) (fun _ _ => rfl)
      refine (congrArg (Gen i Γ) (funext eq)).mp ?_
      apply ih (fun d => t (tail d) (d .vz).val)
        (fun d => (r _).ap (d .vz).property) p (extra a s) m cb G (fun e => (g e).1)
      intro v w
      obtain ⟨u,z,matchAt⟩ := bind w
      have q (e : Env Γ) : G e (v e) = F e (u e) := (g e).2 _ _ (z.real e) (matchAt e)
      exact (congrArg (Gen i Γ) (funext q)).mpr (done _ z)

end Matching.Cellular
