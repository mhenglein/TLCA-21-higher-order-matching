import Visibility

namespace Matching.Visibility

abbrev Roles (Γ : Ctx) := ∀ {a}, Var Γ a → Bool

variable {Γ : Ctx} {a : Ty}

def more (r : Roles Γ) (q : Bool) : Roles (a :: Γ)
  | _, .vz => q
  | _, .vs i => r i

def fixed : {Γ : Ctx} → {a : Ty} → Roles Γ → Tm Γ a → Bool
  | _, _, r, .var x => r x
  | _, _, _, .con _ => true
  | _, _, r, .app f _ => fixed r f
  | _, _, _, .lam _ => false

def next (d : Nat) (q : Bool) := if q then d+1 else d

/-- Only a fully applied head is ever cut. The second component is used
    for a partial application in a neutral spine. -/
def guard (p : Mode) (d : Nat) (q : Bool) (t : Tm Γ a) : Tm Γ a × Tm Γ a :=
  (if q = true ∧ p = some d then .con 0 else t,t)

def prune (p : Mode) : {Γ : Ctx} → {a : Ty} → Roles Γ → Bool → Nat →
    Tm Γ a → Tm Γ a × Tm Γ a
  | _, _, r, _, d, .var x => guard p d (r x) (.var x)
  | _, _, _, _, d, .con i => guard p d true (.con i)
  | _, _, r, _, d, .app f t =>
    let q := fixed r f
    guard p d q (.app (prune p r false d f).2 (prune p r q (next d q) t).1)
  | _, _, r, q, d, .lam t =>
    let u := Tm.lam (prune p (more r q) q d t).1
    (u,u)

theorem intact (t : Tm Γ a) (r : Roles Γ) (q : Bool) (d : Nat) :
    prune none r q d t = (t,t) := by
  induction t generalizing d q <;> simp_all only [prune, guard, reduceCtorEq, and_false, ite_false]

def Realized (q : Bool) (a : Ty) (v : Family a) :=
  if q then Bare a v else Safe a v

def Requested (q : Bool) (a : Ty) (v : Family a) :=
  if q then Reads a v else Safe a v

def Aligned (r : Roles Γ) (e : Envs Γ) :=
  ∀ {b} (i : Var Γ b), Realized (r i) b (fun p => e p i)

theorem aligned_more {r : Roles Γ} {e : Envs Γ} (h : Aligned r e)
    {v : Family a} {q : Bool} (x : Realized q a v) :
    Aligned (more r q) (fun p => extend (v p) (e p)) := by
  intro b i
  cases i with
  | vz => exact x
  | vs i => exact h i

theorem realized_app {b : Ty} {q : Bool} {f : Family (a ⇒ b)} {t : Family a}
    (hf : Realized q (a ⇒ b) f) (ht : Requested q a t) :
    Realized q b (fun p => f p (t p)) := by
  cases q with
  | true => exact bare_app hf ht
  | false =>
    have z : Safe (a ⇒ b) f := hf
    rw [Safe] at z
    exact z _ ht

theorem protect {i : Nat} {q : Bool} (d : Nat) (t : Mode → Tm Γ (.atom i)) (e : Envs Γ)
    (h : Realized q (.atom i) (fun p => eval rigid (e p) (t p))) (wanted : Bool) :
    Requested wanted (.atom i) (fun p => eval rigid (e p) (guard p d q (t p)).1) := by
  have out : Safe (.atom i) (fun p => eval rigid (e p) (guard p d q (t p)).1) := by
    cases q with
    | false => simpa only [guard, Bool.false_eq_true, false_and, ite_false] using
        (show Safe (.atom i) (fun p => eval rigid (e p) (t p)) from h)
    | true =>
      apply cut_head (u := fun p => eval rigid (e p) (t p)) d h
      intro p ne
      simp only [guard, ne, and_false, ite_false]
  cases wanted with
  | false => exact out
  | true => exact (safe_reads_bare _).1 _ out

/-- The meaning of a long term in each mode is safe, or can be read back
    when its enclosing head was rigid. A rigid head can reserve one more
    unit in the budget because its own name must be printed. -/
theorem prune_safe (t : Tm Γ a) (r : Roles Γ) (q : Bool) (d : Nat)
    (e : Envs Γ) (aligned : Aligned r e) :
    (Long t → Requested q a (fun p => eval rigid (e p) (prune p r q d t).1)) ∧
    (Head t → Realized (fixed r t) a
      (fun p => eval rigid (e p) (prune p r false d t).2)) := by
  induction t generalizing q d with
  | var x =>
    constructor
    · intro l; cases l
      exact protect (q := r x) d (fun _ => .var x) e (aligned x) q
    · exact fun _ => aligned x
  | @con Γ a i =>
    constructor
    · intro l; cases l
      rename_i j _hj
      exact protect (i := j) (q := true) d (fun _ => .con i) e (bare_const (.atom j) i) q
    · exact fun _ => bare_const _ i
  | @app Γ a b f t ihf iht =>
    let u := fun p => Tm.app (prune p r false d f).2
      (prune p r (fixed r f) (next d (fixed r f)) t).1
    have z : Head (.app f t) → Realized (fixed r f) b
        (fun p => eval rigid (e p) (u p)) := by
      intro h
      cases h with
      | app hf ht =>
        exact realized_app (f := fun p => eval rigid (e p) (prune p r false d f).2)
          (t := fun p => eval rigid (e p)
            (prune p r (fixed r f) (next d (fixed r f)) t).1)
          ((ihf r false d e aligned).2 hf)
          ((iht r _ _ e aligned).1 ht)
    refine ⟨?_,z⟩
    intro l
    cases l with
    | base h => exact protect (q := fixed r f) d u e (z h) q
  | @lam a Γ b t ih =>
    constructor
    · intro l
      cases l with
      | lam ht =>
        cases q with
        | false =>
          unfold Requested
          simp only [Bool.false_eq_true,ite_false,Safe]
          intro x hx
          exact (ih (more r false) false d (fun p => extend (x p) (e p))
            (aligned_more aligned (v := x) (q := false) hx)).1 ht
        | true =>
          intro n
          let x : Family a := fun _ => (bridge a).up (fun _ => .var n)
          have z := (ih (more r true) true d (fun p => extend (x p) (e p))
            (aligned_more aligned (v := x) (q := true) (bare_var a n))).1 ht
          simp only [Requested,ite_true] at z
          obtain ⟨l,k,w⟩ := z (n+1)
          exact ⟨l,k,fun j hj => congrArg Code.lam (w j hj)⟩
    · intro h; cases h

end Matching.Visibility
