import Routing

/-! A template has local variables and ground holes. It can be filled
    in any larger context. The allowance pays for the local use of
    binders in the template only. Inserted terms have their own bound. -/
namespace Matching.Cellular
open Live Ground Saturation

variable {Γ Δ Θ : Ctx} {a b : Ty} {i n k m : Nat} {I J : Type} {q : Bool}

def cap : Ty → Nat
  | .atom _ => 0
  | .arr a b => max (cap a + b.arity) (cap b) + 1

def pull (ρ : Ren Γ Δ) (e : Assignment Bits Δ) : Assignment Bits Γ := fun j => e (ρ j)

def Limited (Γ : Ctx) (k : Nat) := ∀ {a}, Var Γ a → cap a ≤ k

theorem within (t : Tm Γ a) (p : (higher Γ).length ≤ n) : decide (width t ≤ n) = true :=
  decide_eq_true (Nat.le_trans (by_context t) p)

abbrev Recipe (I : Type) (Δ : Ctx) (a : Ty) := (I → Bool) → Assignment Bits Δ → V a

structure Kit (i : Nat) (Δ : Ctx) (a : Ty) (k : Nat) (q : Bool)
    (g : Recipe I Δ a) : Prop where
  natural : ∀ {X : Type} {R : (X → Bool) → Prop}, Includes R →
    ∀ (r : X → I → Bool) (e : X → Assignment Bits Δ),
    (∀ j, R (fun x => r x j)) →
    (∀ {b} (j : Var Δ b), Route R b (fun x => e x j)) →
    Route R a (fun x => g (r x) (e x))
  build : ∀ {Θ : Ctx} (ρ : Ren Δ Θ) (u : I → Tm Θ (.atom i)) {n : Nat},
    (higher Θ).length + k ≤ n → (∀ j, Long (u j) ∧ narrow n (u j) = true) →
    ∃ t : Tm Θ a, Form t q ∧ narrow n t = true ∧
      ∀ e : Assignment Bits Θ, eval off e t = g (fun j => eval off e (u j)) (pull ρ e)

variable {g : Recipe I Δ a}

theorem Kit.relabel (s : Kit i Δ a k q g) (φ : I → J) :
    Kit i Δ a k q (fun v d => g (fun j => v (φ j)) d) := by
  refine ⟨?_,?_⟩
  · intro X R h r e hr he
    exact s.natural h (fun x j => r x (φ j)) e (fun j => hr (φ j)) he
  · intro Θ ρ u n p h
    exact s.build ρ (fun j => u (φ j)) p (fun j => h (φ j))

theorem Kit.larger (s : Kit i Δ a k q g) (p : k ≤ m) :
    Kit i Δ a m q g :=
  ⟨s.natural,fun {_} ρ u {_} d h =>
    s.build ρ u (Nat.le_trans (Nat.add_le_add_left p _) d) h⟩

theorem Kit.remap (s : Kit i Δ a k q g) (τ : Ren Δ Γ) :
    Kit i Γ a k q (fun v d => g v (pull τ d)) := by
  refine ⟨?_,?_⟩
  · intro X R h r e hr he
    exact s.natural h r (fun x => pull τ (e x)) hr (fun j => he (τ j))
  · intro Θ ρ u n p h
    exact s.build (fun j => ρ (τ j)) u p h

theorem Kit.project (x : Var Δ a) :
    Kit i Δ a k false (I := I) (fun _ d => d x) := by
  refine ⟨fun _ _ _ _ e => e x,?_⟩
  intro Θ ρ u n p _
  exact ⟨.var (ρ x),Head.var _,within _ (by omega),fun _ => rfl⟩

theorem Kit.empty (i j k : Nat) (Δ : Ctx) :
    Kit i Δ (.atom j) k true (I := I) (fun _ _ => false) :=
  ⟨fun h _ _ _ _ => h false,
    fun {_} _ _ {_} _ _ => ⟨.con 0,Long.base (.con _),rfl,fun _ => rfl⟩⟩

theorem Kit.asLong {g : Recipe I Δ (.atom j)} (s : Kit i Δ (.atom j) k false g) :
    Kit i Δ (.atom j) k true g := by
  refine ⟨s.natural,?_⟩
  intro Θ ρ u n p h
  obtain ⟨t,l,w,e⟩ := s.build ρ u p h
  exact ⟨t,Long.base l,w,e⟩

theorem Kit.ap {f : Recipe I Δ (a ⇒ b)} (s : Kit i Δ (a ⇒ b) k false f)
    (t : Kit i Δ a k true g) : Kit i Δ b k false (fun v d => f v d (g v d)) := by
  refine ⟨?_,?_⟩
  · intro X R h r e hr he
    exact s.natural h r e hr he _ (t.natural h r e hr he)
  · intro Θ ρ u n p h
    obtain ⟨y,l,w,e⟩ := s.build ρ u p h
    obtain ⟨z,l',w',e'⟩ := t.build ρ u p h
    refine ⟨.app y z,Head.app l l',?_,fun d => ?_⟩
    · exact (Bool.and_eq_true _ _).mpr
        ⟨within _ (by omega),(Bool.and_eq_true _ _).mpr ⟨w,w'⟩⟩
    · change eval off d y (eval off d z) = _
      rw [e,e']

theorem Kit.real (s : Kit i Δ a k q g) (v : I → Bool) (d : Env Δ) :
    Real a (g v (raw d)) := by
  let u : I → Tm (.atom i :: Δ) (.atom i) :=
    fun j => if v j then .var .vz else .con 0
  let n := (higher (.atom i :: Δ)).length + k
  have ok : ∀ j, Long (u j) ∧ narrow n (u j) = true := by
    intro j
    unfold u
    split
    · exact ⟨.base (.var _),within _ (Nat.le_add_right _ _)⟩
    · exact ⟨.base (.con _),rfl⟩
  obtain ⟨t,_,_,e⟩ := s.build shift u (Nat.le_refl n) ok
  let env := @add Δ (.atom i) ⟨true,.bit i true⟩ d
  have eq : (fun j => eval off (raw env) (u j)) = v := by
    funext j
    dsimp only [u]
    cases v j <;> rfl
  have h := e (raw env)
  rw [eq] at h
  rw [← show run t env = g v (raw d) from h]
  exact run_real t env

theorem keeps (t : Tm Γ a) (ρ : Ren Γ Δ) :
    (Long t → Long (ren ρ t)) ∧ (Head t → Head (ren ρ t)) := by
  induction t generalizing Δ with
  | var => exact ⟨by intro h; cases h; exact .base (.var _),fun _ => .var _⟩
  | con => exact ⟨by intro h; cases h; exact .base (.con _),fun _ => .con _⟩
  | lam _ ih =>
    exact ⟨by intro h; cases h; exact .lam ((ih _).1 (by assumption)), by intro h; cases h⟩
  | app _ _ l r =>
    have p : ∀ {Γ : Ctx} {a b : Ty} {f : Tm Γ (a ⇒ b)} {u : Tm Γ a},
        Head (.app f u) → Head f ∧ Long u := by
      intro _ _ _ _ _ h; cases h; exact ⟨by assumption,by assumption⟩
    constructor
    · intro h; cases h with
      | base h => exact .base (.app ((l ρ).2 (p h).1) ((r ρ).1 (p h).2))
    · intro h; exact .app ((l ρ).2 (p h).1) ((r ρ).1 (p h).2)

theorem Kit.bind {g : Recipe I (a :: Δ) b} (s : Kit i (a :: Δ) b k true g) :
    Kit i Δ (a ⇒ b) (k+1) true (fun v d x => g v (extend x d)) := by
  constructor
  · intro X R h r e hr he
    intro y hy
    apply s.natural h r (fun x => extend (y x) (e x)) hr
    intro c j
    cases j with
    | vz => exact hy
    | vs j => exact he j
  · intro Θ ρ u n p h
    have le : (higher (a :: Θ)).length + k ≤ n := by
      rw [higher_cons]
      cases a <;> simp only [charge] <;> omega
    obtain ⟨t,l,w,e⟩ := s.build (rlift ρ) (fun j => ren shift (u j)) le
      (fun j => ⟨(keeps _ _).1 (h j).1,ren_narrow (u j) shift (h j).2⟩)
    · refine ⟨.lam t,Long.lam l,(Bool.and_eq_true _ _).mpr ⟨within _ (by omega),w⟩,?_⟩
      intro d
      funext x
      change eval off (extend x d) t = _
      erw [e]
      simp only [eval_ren,shift,extend]
      congr 1
      funext _ j; cases j <;> rfl

end Matching.Cellular
