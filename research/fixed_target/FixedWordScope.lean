import FixedWordClass

/-! # Where can a Church test be inserted?

Visit the arguments of a long neutral term. An argument is closed
at its point of use if none of the older levels occur inside it.
At a deepest failure, the argument can only be a constant function
returning a ground term from the older context. -/
namespace Matching.Fixed.Functional

open Adversary
open Adversary.Trim (C one)
open Adversary.Powers (Counts Model dark up)
open Scan (O D One)
variable {Γ Δ : Ctx} {S T : Ty} {n : Nat}

def independent (n : Nat) : Code → Bool
  | .var i => decide (n ≤ i)
  | .con _ => true
  | .app _ f x => independent n f && independent n x
  | .lam t => independent n t

/-- All arguments, including their own subarguments, must be closed.
The indices in Code are levels, starting at zero at the outside. -/
def localArgs : Nat → Code → Bool
  | _, .var _ | _, .con _ => true
  | d, .app _ f x => localArgs d f && localArgs d x && independent d x
  | d, .lam t => localArgs (d+1) t

/-- A renaming can remove any interval of levels unused by a term.
New binders above the interval are retained. -/
def skips (n m : Nat) : Code → Prop
  | .var i => i < n ∨ m ≤ i
  | .con _ => True
  | .app _ f x => skips n m f ∧ skips n m x
  | .lam t => skips n m t

theorem independent_skips (w : Code) (k : independent n w = true) (m : Nat) :
    skips m n w := by
  induction w with
  | var => exact .inr (of_decide_eq_true k)
  | con => trivial
  | app _ _ _ l r =>
    obtain ⟨c,d⟩ := (Bool.and_eq_true _ _).mp k
    exact ⟨l c,r d⟩
  | lam _ h => exact h k

theorem independent_lower (w : Code) {m : Nat} (k : independent m w = true) (p : n ≤ m) :
    independent n w = true := by
  induction w with
  | var => exact decide_eq_true (Nat.le_trans p (of_decide_eq_true k))
  | con => rfl
  | app _ _ _ l r =>
    obtain ⟨c,d⟩ := (Bool.and_eq_true _ _).mp k
    exact (Bool.and_eq_true _ _).mpr ⟨l c,r d⟩
  | lam _ h => exact h k

theorem lift_unused (t : Tm Γ S) {m : Nat} (p : skips n m (code t))
    (ρ : Ren Δ Γ) (k : ∀ {a} (i : Var Γ a), i.level < n ∨ m ≤ i.level → ∃ j, ρ j = i) :
    ∃ u : Tm Δ S, ren ρ u = t := by
  induction t generalizing Δ with
  | var i =>
    obtain ⟨j,e⟩ := k i p
    exact ⟨.var j,congrArg Tm.var e⟩
  | con i => exact ⟨.con i,rfl⟩
  | app _ _ l r =>
    obtain ⟨u,rfl⟩ := l p.1 ρ k
    obtain ⟨v,rfl⟩ := r p.2 ρ k
    exact ⟨.app u v,rfl⟩
  | @lam a _ _ t ih =>
    have h : ∀ {b} (i : Var (a :: _) b), i.level < n ∨ m ≤ i.level →
        ∃ j, rlift ρ j = i := by
      intro _ i e
      cases i with
      | vz => exact ⟨.vz,rfl⟩
      | vs i =>
        obtain ⟨j,rfl⟩ := k i e
        exact ⟨.vs j,rfl⟩
    obtain ⟨u,rfl⟩ := ih p (rlift ρ) h
    exact ⟨.lam u,rfl⟩

theorem head_skips (v : Tm Γ S) (b : Head v) (p : localArgs Γ.length (code v) = true)
    (h : independent n (code v) = false) (k : n ≤ Γ.length) :
    skips n Γ.length (code v) := by
  induction v with
  | var i =>
    exact Or.inl (Nat.lt_of_not_ge (fun e => Bool.false_ne_true (h.symm.trans (decide_eq_true e))))
  | con => cases h
  | lam => cases b
  | app f x ih _ =>
    cases b with
    | app y _ =>
      simp only [code,localArgs,Bool.and_eq_true] at p
      rw [code,independent,independent_lower _ p.2 k,Bool.and_true] at h
      exact ⟨ih y p.1.1 h k,independent_skips _ p.2 _⟩

/-- Ignore the inputs of S and return a ground term from the outer context. -/
def delay : (S : Ty) → One S → {Γ : Ctx} → Tm Γ O → Tm Γ S
  | .atom 0, _, _, x => x
  | .atom (i+1), p, _, _ => False.elim (Nat.succ_ne_zero i p)
  | .arr _ b, p, _, x => .lam (delay b p.2 (ren shift x))

theorem lift_body (v : Tm Γ S) (p : Uses [] v) (l : Long v)
    (q : localArgs Γ.length (code v) = true) (h : independent n (code v) = false)
    (k : n ≤ Γ.length) (ρ : Ren Δ Γ) (r : ∀ {a} (i : Var Γ a), i.level < n → ∃ j, ρ j = i) :
    ∃ x : Tm Δ O, Uses [] x ∧ delay S (use_type p) (ren ρ x) = v := by
  induction S generalizing Γ with
  | atom i =>
    have e : i = 0 := use_type p
    subst i
    cases l with
    | base b =>
      obtain ⟨x,c⟩ := lift_unused v (head_skips v b q h k) ρ
        (fun j w => r j (w.resolve_right (Nat.not_le.mpr j.lt)))
      exact ⟨x,(uses_ren _ _ ρ).mp (c.symm ▸ p),c⟩
  | arr a b _ ih =>
    cases l with
    | lam m =>
      obtain ⟨x,u,d⟩ := ih _ p.2 m q h (Nat.le_succ_of_le k)
        (fun j => Var.vs (ρ j)) (by
          intro _ j g
          cases j with
          | vz => exact False.elim (Nat.not_lt.mpr k g)
          | vs j =>
            obtain ⟨i,rfl⟩ := r j g
            exact ⟨i,rfl⟩)
      refine ⟨x,u,?_⟩
      rw [delay,ren_ren]
      exact congrArg Tm.lam d

def hold : (S : Ty) → Option Nat → Model S
  | .atom _, y => y
  | .arr _ b, y => fun _ => hold b y

def inspect : (S : Ty) → Model S → Option Nat
  | .atom _, x => x
  | .arr a b, x => inspect b (x (point a))

theorem inspect_hold (S : Ty) (v : Option Nat) : inspect S (hold S v) = v := by
  induction S with
  | atom => rfl
  | arr _ _ _ ih => exact ih

theorem finite_hold (S : Ty) (i : Nat) : Finite S (hold S (some i)) := by
  induction S with
  | atom => exact ⟨_,rfl⟩
  | arr _ _ _ ih => exact fun _ _ => ih

theorem finite_inspect (S : Ty) (v : Model S) (p : Finite S v) :
    ∃ i, inspect S v = some i := by
  induction S with
  | atom => exact p
  | arr a _ _ ih => exact ih _ (p _ (finite_point a))

theorem delay_pure (S : Ty) (d : One S) (x : Tm Γ O) (p : Uses [] x) :
    Uses [] (delay S d x) := by
  induction S generalizing Γ with
  | atom i =>
    have e : i = 0 := d
    subst i
    exact p
  | arr _ _ _ ih =>
    exact ⟨d.1,ih _ _ ((uses_ren _ _ shift).mpr p)⟩

theorem delay_sub (S : Ty) (d : One S) (σ : Sub Γ Δ) (x : Tm Γ O) :
    sub σ (delay S d x) = delay S d (sub σ x) := by
  induction S generalizing Γ Δ with
  | atom i =>
    have e : i = 0 := d
    subst i
    rfl
  | arr a _ _ ih =>
    rw [delay,sub,delay,ih,sub_ren,ren_sub]
    rfl

theorem delay_holds (S : Ty) (d : One S) (e : Assignment Counts Γ) (x : Tm Γ O) :
    eval dark e (delay S d x) = hold S (eval dark e x) := by
  induction S generalizing Γ with
  | atom i =>
    have h : i = 0 := d
    subst i
    rfl
  | arr a _ _ ih =>
    funext y
    exact (ih _ (extend y e) (ren shift x)).trans (by rw [eval_ren]; rfl)

/-- A neutral prefix can be made to return any finite value at its
remaining type. Make its head ignore the arguments already supplied.
Those arguments may contain further occurrences of the same head. -/
theorem set_head (f : Tm Γ S) (p : Uses [] f) (b : Head f) (v : Model S) (m : Finite S v) :
    ∃ e : Assignment Counts Γ, (∀ {a} (i : Var Γ a), Finite a (e i)) ∧ eval dark e f = v := by
  induction f with
  | @var Γ S j =>
    let e : Assignment Counts Γ := fun {a} i =>
      if h : a = S then h.symm ▸ v else point a
    refine ⟨e,?_,?_⟩
    · intro a i
      dsimp only [e]
      split
      · next h => subst a; exact m
      · exact finite_point _
    · simp [eval,e]
  | con => cases p.2
  | lam => cases b
  | @app _ a b f x l _ =>
    cases b with
    | app y _ =>
      obtain ⟨e,h,k⟩ := l p.1 y (fun _ => v) (fun _ _ => m)
      exact ⟨e,h,by rw [eval,k]⟩


/-- The variable at level Γ.length is the ground hole. The residual
arguments after that position can be entirely arbitrary. -/
def Slot (u : Tm Γ S) : Prop :=
  ∃ (m : Tm (O :: Γ) S) (x : Tm Γ O) (e : Assignment Counts Γ) (i : Nat),
    Uses [] m ∧ Uses [] x ∧ sub (Matching.single x) m = u ∧
    eval dark e x = some i ∧ ∀ v, eval dark (extend v e) m = hold S (up v)

theorem slot (f : Tm Γ (T ⇒ S)) (u : Tm Γ T)
    (p : Uses [] f) (b : Head f) (a : Uses [] u) (l : Long u)
    (q : localArgs Γ.length (code u) = true) (c : independent Γ.length (code u) = false) :
    Slot (.app f u) := by
  obtain ⟨x,h,k⟩ := lift_body u a l q c (Nat.le_refl _) (fun j => j)
    (fun j _ => ⟨j,rfl⟩)
  rw [ren_id] at k
  let read : Model (T ⇒ S) := fun v => hold S (up (inspect T v))
  have ok : Finite (T ⇒ S) read := by
    intro v s
    obtain ⟨i,z⟩ := finite_inspect _ _ s
    unfold read
    rw [z]
    exact finite_hold S (i+1)
  obtain ⟨e,g,y⟩ := set_head f p b read ok
  obtain ⟨i,r⟩ := finite_eval x h e g
  refine ⟨.app (ren shift f) (delay T (use_type a) (.var .vz)),x,e,i,
    ⟨(uses_ren _ _ _).mpr p,delay_pure _ _ _ atom_ok⟩,h,?_,r,?_⟩
  · rw [sub,sub_ren,delay_sub]
    exact congr (congrArg Tm.app (sub_id f)) k
  · intro v
    rw [eval,eval_ren,delay_holds]
    change eval dark e f (hold T v) = _
    rw [y]
    exact congrArg (fun w => hold S (up w)) (inspect_hold T v)

theorem Slot.ap {f : Tm Γ (T ⇒ S)} (a : Slot f) {u : Tm Γ T} (p : Uses [] u) :
    Slot (.app f u) := by
  obtain ⟨m,x,e,i,h,l,rfl,c,d⟩ := a
  refine ⟨.app m (ren shift u),x,e,i,⟨h,(uses_ren _ _ _).mpr p⟩,l,?_,c,?_⟩
  · rw [sub,sub_ren]
    exact congrArg (Tm.app _) (sub_id u)
  · intro v
    rw [eval,d]
    rfl

theorem Slot.ground {u : Tm Γ O} (a : Slot u) :
    ∃ (f : Tm Γ D) (x : Tm Γ O), Uses [] f ∧ Uses [] x ∧ Step f x ∧ Conv (.app f x) u := by
  obtain ⟨m,x,e,i,h,l,rfl,c,d⟩ := a
  exact ⟨.lam m,x,⟨atom_ok,h⟩,l,⟨e,i,funext d,c⟩,.beta _ _⟩

end Matching.Fixed.Functional
