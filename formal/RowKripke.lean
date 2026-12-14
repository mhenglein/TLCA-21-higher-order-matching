import FiniteModel

/-!
Bounded rows for the unannotated relaxation. The arrow rule takes all maps
of at most k rows into the expanded child. This is a proof system. No
finite carrier enumeration, saturation algorithm or limit theorem is assumed.
-/
namespace Matching.Rows

variable {D : Nat → Type} {K : Sig} {C : Constants D} {k : Nat} {a c : Ty}

/-- A set of available columns, with type part of the key. -/
structure World (D : Nat → Type) (k : Nat) where
  n : Nat
  small : n ≤ k
  given : ∀ a, (Fin n → Val D a) → Prop

inductive Extra (w : World D k) {m : Nat} (r : Fin m → Fin w.n)
    {a : Ty} (u : Fin m → Val D a) : (c : Ty) → (Fin m → Val D c) → Prop where
  | old {c : Ty} {x : Fin w.n → Val D c} (hx : w.given c x) :
      Extra w r u c (fun i => x (r i))
  | fresh : Extra w r u a u

def World.add (w : World D k) {m : Nat} (h : m ≤ k) (r : Fin m → Fin w.n)
    (u : Fin m → Val D a) : World D k := ⟨m, h, Extra w r u⟩

def Maps (w z : World D k) (r : Fin z.n → Fin w.n) :=
  ∀ {a} {x : Fin w.n → Val D a}, w.given a x → z.given a (fun i => x (r i))

/-- False marks a head with a prefix of its arguments. True marks a long goal. -/
inductive Der (K : Sig) (C : Constants D) (k : Nat) :
    (w : World D k) → (a : Ty) → (Fin w.n → Val D a) → Bool → Prop where
  | var {w a x} (h : w.given a x) : Der K C k w a x false
  | con {w a i} (h : Allowed K a i) : Der K C k w a (fun _ => C a i) false
  | app {w a c} {f : Fin w.n → Val D (a ⇒ c)} {x : Fin w.n → Val D a}
      (hf : Der K C k w (a ⇒ c) f false) (hx : Der K C k w a x true) :
      Der K C k w c (fun i => f i (x i)) false
  | base {w i v} (h : Der K C k w (.atom i) v false) : Der K C k w (.atom i) v true
  | lam {w : World D k} {a c} {f : Fin w.n → Val D (a ⇒ c)}
      (h : ∀ {m} (hm : m ≤ k) (r : Fin m → Fin w.n) (u : Fin m → Val D a),
        Der K C k (w.add hm r u) c (fun i => f (r i) (u i)) true) :
      Der K C k w (a ⇒ c) f true

variable {w z : World D k} {v : Fin w.n → Val D a} {q : Bool}

theorem reindex (d : Der K C k w a v q) (r : Fin z.n → Fin w.n) (h : Maps w z r) :
    Der K C k z a (fun i => v (r i)) q := by
  induction d generalizing z with
  | var hx => exact .var (h hx)
  | con hc => exact .con hc
  | app _ _ ihf ihx => exact .app (ihf r h) (ihx r h)
  | base _ ih => exact .base (ih r h)
  | lam _ ih =>
    apply Der.lam
    intro m hm s u
    apply ih hm (fun i => r (s i)) u (z := z.add hm s u) id
    intro b x hx
    cases hx with
    | old hu => exact Extra.old (h hu)
    | fresh => exact Extra.fresh

/-- A Kripke logical relation of varying arity in the sense of Jung and
Tiuryn, with a single numerical bound on the arities. -/
structure System (D : Nat → Type) (k : Nat) where
  Obj : Type
  n : Obj → Nat
  small : ∀ t, n t ≤ k
  step : ∀ t z, (Fin (n z) → Fin (n t)) → Prop
  refl : ∀ t, step t t id
  trans : ∀ {s t z r u}, step s t r → step t z u → step s z (fun i => r (u i))
  ground : ∀ t i, (Fin (n t) → D i) → Prop
  pull : ∀ {s t r i v}, step s t r → ground s i v → ground t i (fun j => v (r j))

def Lift (R : System D k) : (a : Ty) → (t : R.Obj) → (Fin (R.n t) → Val D a) → Prop
  | .atom i, t, v => R.ground t i v
  | .arr a c, t, f =>
    ∀ (s : R.Obj) (r : Fin (R.n s) → Fin (R.n t)), R.step t s r →
      ∀ x : Fin (R.n s) → Val D a, Lift R a s x → Lift R c s (fun j => f (r j) (x j))

def Respects (R : System D k) (K : Sig) (C : Constants D) :=
  ∀ {a i}, Allowed K a i → ∀ t, Lift R a t (fun _ => C a i)

variable {R : System D k}

theorem pull {s t : R.Obj} {r : Fin (R.n t) → Fin (R.n s)}
    {x : Fin (R.n s) → Val D a} (h : R.step s t r) (hx : Lift R a s x) :
    Lift R a t (fun i => x (r i)) := by
  cases a with
  | atom i => exact R.pull h hx
  | arr a c =>
    rw [Lift] at hx ⊢
    intro z u hu
    exact hx z _ (R.trans h hu)

theorem invoke {t : R.Obj} {f : Fin (R.n t) → Val D (a ⇒ c)}
    {x : Fin (R.n t) → Val D a} (hf : Lift R (a ⇒ c) t f) (hx : Lift R a t x) :
    Lift R c t (fun i => f i (x i)) := by
  rw [Lift] at hf
  exact hf t id (R.refl t) x hx

def Inputs (w : World D k) (R : System D k) (t : R.Obj) (r : Fin (R.n t) → Fin w.n) :=
  ∀ {a} {x : Fin w.n → Val D a}, w.given a x → Lift R a t (fun i => x (r i))

theorem preserve (hc : Respects R K C) (d : Der K C k w a v q)
    (t : R.Obj) (r : Fin (R.n t) → Fin w.n) (h : Inputs w R t r) :
    Lift R a t (fun i => v (r i)) := by
  induction d generalizing t with
  | var hx => exact h hx
  | con hx => exact hc hx t
  | app _ _ ihf ihx => exact invoke (ihf t r h) (ihx t r h)
  | base _ ih => exact ih t r h
  | lam _ ih =>
    rw [Lift]
    intro s u hu x hx
    apply ih (R.small s) (fun j => r (u j)) x s id
    intro b y hy
    cases hy with
    | old hg => exact pull hu (h hg)
    | fresh => exact hx

/-- Every available column acts as a variable. Related ground columns are
exactly those that can be derived using these variables. -/
abbrev canonical (K : Sig) (C : Constants D) (k : Nat) : System D k where
  Obj := World D k
  n := World.n
  small := World.small
  step := Maps
  refl := fun _ _ _ h => h
  trans := fun {_ _ _ _ _} h g {_ _} e => g (h e)
  ground := fun w i v => Der K C k w (.atom i) v true
  pull := fun h d => reindex d _ h

/-- Reflection of neutral columns and reification at a long goal.
The type decreases even if a new row map repeats every position. -/
theorem reflect_reify (K : Sig) (C : Constants D) (k : Nat) (a : Ty) :
    (∀ (w : World D k) (v : Fin w.n → Val D a),
      Der K C k w a v false → Lift (canonical K C k) a w v) ∧
    (∀ (w : World D k) (v : Fin w.n → Val D a),
      Lift (canonical K C k) a w v → Der K C k w a v true) := by
  induction a with
  | atom i =>
    constructor
    · intro w v d
      rw [Lift]
      exact Der.base d
    · intro w v h
      rw [Lift] at h
      exact h
  | arr a c iha ihc =>
    constructor
    · intro w f d
      rw [Lift]
      intro z r h x hx
      exact ihc.1 z _ (.app (reindex d r h) (iha.2 z x hx))
    · intro w f h
      rw [Lift] at h
      apply Der.lam
      intro m hm r u
      let z := w.add hm r u
      have hr : Maps w z r := fun {_ _} g => Extra.old g
      have hu : Der K C k z a u false := .var Extra.fresh
      exact ihc.2 z _ (h z r hr u (iha.1 z u hu))

theorem constants (K : Sig) (C : Constants D) (k : Nat) :
    Respects (canonical K C k) K C := by
  intro a i h t
  exact (reflect_reify K C k a).1 t _ (.con h)

theorem characterize :
    Der K C k w a v true ↔
      ∀ (R : System D k), Respects R K C → ∀ (t : R.Obj)
        (r : Fin (R.n t) → Fin w.n), Inputs w R t r → Lift R a t (fun i => v (r i)) := by
  constructor
  · intro d R hc
    exact preserve hc d
  · intro h
    apply (reflect_reify K C k a).2
    apply h (canonical K C k) (constants K C k) w id
    intro b x hx
    exact (reflect_reify K C k b).1 w x (.var hx)

theorem canonical_iff :
    Der K C k w a v true ↔ Lift (canonical K C k) a w v := by
  constructor
  · intro d
    apply preserve (constants K C k) d w id
    intro b x hx
    exact (reflect_reify K C k b).1 w x (.var hx)
  · exact (reflect_reify K C k a).2 w v

/-- A row map may send each variable to a separately derived long column. -/
theorem substitute (d : Der K C k w a v q) (r : Fin z.n → Fin w.n)
    (h : ∀ {b} {x : Fin w.n → Val D b}, w.given b x →
      Der K C k z b (fun i => x (r i)) true) :
    Der K C k z a (fun i => v (r i)) true := by
  apply canonical_iff.mpr
  apply preserve (constants K C k) d z r
  intro b x hx
  exact canonical_iff.mp (h hx)

theorem application {f : Fin w.n → Val D (a ⇒ c)} {x : Fin w.n → Val D a}
    (hf : Der K C k w (a ⇒ c) f true) (hx : Der K C k w a x true) :
    Der K C k w c (fun i => f i (x i)) true :=
  canonical_iff.mpr (invoke (canonical_iff.mp hf) (canonical_iff.mp hx))

/-- Arbitrary terms can be evaluated in the lifted relation, including
lambda terms with redexes. -/
theorem term {Γ : Ctx} (t : Tm Γ a) (hu : Uses K t) (hc : Respects R K C)
    (s : R.Obj) (e : Fin (R.n s) → Assignment D Γ)
    (he : ∀ {b} (x : Var Γ b), Lift R b s (fun i => e i x)) :
    Lift R a s (fun i => eval C (e i) t) := by
  induction t generalizing s with
  | var x => exact he x
  | con i => exact hc hu s
  | app f x ihf ihx =>
    rw [Uses] at hu
    exact invoke (ihf hu.1 s e he) (ihx hu.2 s e he)
  | @lam a Γ c t ih =>
    rw [Lift]
    intro z r hr u h
    apply ih (by exact hu) z (fun i => extend (u i) (e (r i)))
    intro b x
    cases x with
    | vz => exact h
    | vs y => exact pull hr (he y)

theorem evaluate {Γ : Ctx} (t : Tm Γ a) (hu : Uses K t)
    (e : Fin w.n → Assignment D Γ)
    (he : ∀ {b} (x : Var Γ b), Der K C k w b (fun i => e i x) true) :
    Der K C k w a (fun i => eval C (e i) t) true := by
  apply canonical_iff.mpr
  apply term t hu (constants K C k) w e
  intro b x
  exact canonical_iff.mp (he x)

def root (D : Nat → Type) (hk : 1 ≤ k) : World D k := ⟨1, hk, fun _ _ => False⟩

def Pass (K : Sig) (C : Constants D) (hk : 1 ≤ k) (a : Ty) (x : Val D a) :=
  Der K C k (root D hk) a (fun _ => x) true

theorem invariant {hk : 1 ≤ k} {x : Val D a} :
    Pass K C hk a x ↔
      ∀ (R : System D k), Respects R K C → ∀ t, Lift R a t (fun _ => x) := by
  unfold Pass
  rw [characterize]
  constructor
  · intro h R hc t
    exact h R hc t (fun _ => (0 : Fin 1)) (fun {_ _} g => False.elim g)
  · intro h R hc t _ _
    exact h R hc t

/-- Full equality in the target frame is necessary. -/
def Wins (P : Problem) (e : Assignment (frame P.rhs).Base P.unknowns) :=
  eval (frame P.rhs).interp e P.lhs = (frame P.rhs).denote P.rhs

def Retains (P : Problem) (hk : 1 ≤ k) (e : Assignment (frame P.rhs).Base P.unknowns) :=
  ∀ {a} (x : Var P.unknowns a), Pass P.alphabet (frame P.rhs).interp hk a (e x)

def Reads (P : Problem) (e : Assignment (frame P.rhs).Base P.unknowns) :=
  ((frame P.rhs).view P.result).down (eval (frame P.rhs).interp e P.lhs) 0 = some (nf P.rhs)

theorem read_of_win {P : Problem} {e : Assignment (frame P.rhs).Base P.unknowns}
    (h : Wins P e) : Reads P e := by
  unfold Reads
  rw [h]
  exact ((frame P.rhs).accurate_nf P.rhs).2 ⟨fun _ p => p,Nat.lt_succ_self _⟩

/-- The same tuple works for every bound, even though the premises
of a relaxed lambda may have unrelated proofs. -/
theorem simultaneous {P : Problem} (h : Solvable P) :
    ∃ e : Assignment (frame P.rhs).Base P.unknowns, Wins P e ∧ ∀ k (hk : 1 ≤ k), Retains P hk e := by
  obtain ⟨n,hs⟩ := (eventually P).mp h
  obtain ⟨σ,hs,hg⟩ := search_iff.mp hs
  refine ⟨@values _ (frame P.rhs) σ, (solves_iff_model P σ).mp hs, ?_⟩
  intro k hk a x
  unfold Pass
  apply evaluate (σ x) (hg x).2.1 (fun _ => (frame P.rhs).env)
  intro _ y
  cases y

theorem reject {P : Problem} {hk : 1 ≤ k}
    (h : ¬ ∃ e : Assignment (frame P.rhs).Base P.unknowns, Wins P e ∧ Retains P hk e) :
    ¬ Solvable P := by
  intro sol
  obtain ⟨e,win,all⟩ := simultaneous sol
  exact h ⟨e,win,all k hk⟩

theorem reject_read {P : Problem} {hk : 1 ≤ k}
    (h : ¬ ∃ e : Assignment (frame P.rhs).Base P.unknowns, Reads P e ∧ Retains P hk e) :
    ¬ Solvable P := by
  apply reject (hk := hk)
  rintro ⟨e,win,r⟩
  exact h ⟨e,read_of_win win,r⟩

/-- One relation system suffices to test all closed components at once. -/
def Related (P : Problem) (R : System (frame P.rhs).Base k)
    (e : Assignment (frame P.rhs).Base P.unknowns) :=
  ∀ {a} (x : Var P.unknowns a) (t : R.Obj), Lift R a t (fun _ => e x)

theorem separator (P : Problem) (hk : 1 ≤ k)
    (test : (Assignment (frame P.rhs).Base P.unknowns) → Prop) :
    (¬ ∃ e : Assignment (frame P.rhs).Base P.unknowns, test e ∧ Retains P hk e) ↔
      ∃ R : System (frame P.rhs).Base k, Respects R P.alphabet (frame P.rhs).interp ∧
        ¬ ∃ e : Assignment (frame P.rhs).Base P.unknowns, test e ∧ Related P R e := by
  constructor
  · intro no
    refine ⟨canonical P.alphabet (frame P.rhs).interp k, constants _ _ _, ?_⟩
    rintro ⟨e,h,rel⟩
    apply no
    refine ⟨@e,h,?_⟩
    intro a x
    exact canonical_iff.mpr (rel x (root _ hk))
  · rintro ⟨R,hc,no⟩ ⟨e,h,r⟩
    apply no
    refine ⟨@e,h,?_⟩
    intro a x
    exact invariant.mp (r x) R hc

/-- Smaller budgets can use every system available at that budget
as a system at the larger budget, with the same relations. -/
def enlarge {l : Nat} (R : System D k) (h : k ≤ l) : System D l :=
  { R with small := fun t => Nat.le_trans (R.small t) h }

theorem same {l : Nat} (h : k ≤ l) (R : System D k)
    (a : Ty) (t : R.Obj) (x : Fin (R.n t) → Val D a) :
    Lift (enlarge R h) a t x ↔ Lift R a t x := by
  induction a generalizing t with
  | atom i => rfl
  | arr a c iha ihc =>
    constructor
    · intro hf s r hr u hu
      exact (ihc s _).mp (hf s r hr u ((iha s u).mpr hu))
    · intro hf s r hr u hu
      exact (ihc s _).mpr (hf s r hr u ((iha s u).mp hu))

theorem decrease {l : Nat} {hk : 1 ≤ k} {hl : 1 ≤ l} {x : Val D a}
    (h : k ≤ l) (p : Pass K C hl a x) : Pass K C hk a x := by
  apply invariant.mpr
  intro R hc t
  apply (same h R a t _).mp
  apply invariant.mp p (enlarge R h) _ t
  intro b i hi z
  exact (same h R b z _).mpr (hc hi z)

end Matching.Rows
