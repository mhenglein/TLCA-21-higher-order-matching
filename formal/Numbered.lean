import Tally

/-! Assign disjoint intervals to occurrences, in postorder. An experiment
    cuts the whole saturated head owning its index. At a neutral prefix
    only the arguments have been visited. -/
namespace Matching.Tally
open Visibility

variable {Γ : Ctx} {a : Ty} {w : Price}

def charge (w : Price) (r : Roles Γ) (t : Tm Γ a) :=
  if fixed r t then w (label a (code t)) else 0

def below (w : Price) : {Γ : Ctx} → {a : Ty} → Roles Γ → Bool → Tm Γ a → Nat
  | _,_,_,_,.var _ | _,_,_,_,.con _ => 0
  | _,_,r,q,.lam t => below w (more r q) q t + charge w (more r q) t
  | _,_,r,_,.app f t => below w r false f + (below w r (fixed r f) t + charge w r t)

/-- For a long term. Count only constants and variables introduced
    in argument blocks of rigid heads. -/
def count (w : Price) (r : Roles Γ) (q : Bool) (t : Tm Γ a) :=
  below w r q t + charge w r t

def replace (p : Mode) (d k : Nat) (t : Tm Γ a) : Tm Γ a × Tm Γ a :=
  (if hit p d k then .con 0 else t,t)

def cut (w : Price) (p : Mode) : {Γ : Ctx} → {a : Ty} → Roles Γ → Bool → Nat →
    Tm Γ a → Tm Γ a × Tm Γ a
  | _, _, r, _, d, .var x => replace p d (charge w r (.var x)) (.var x)
  | _, a, r, _, d, .con i => replace p d (charge w r (.con i : Tm _ a)) (.con i)
  | _, _, r, _, d, .app f t =>
    let u := (cut w p r false d f).2
    let v := (cut w p r (fixed r f) (d + below w r false f) t).1
    replace p (d + below w r false (.app f t)) (charge w r (.app f t)) (.app u v)
  | _, _, r, q, d, .lam t =>
    let u := Tm.lam (cut w p (more r q) q d t).1
    (u,u)

theorem original (w : Price) (t : Tm Γ a) (r : Roles Γ) (q : Bool) (d : Nat) :
    cut w none r q d t = (t,t) := by
  induction t generalizing d q <;> simp_all only [cut, replace, hit, Bool.false_eq_true, ite_false]

def Source (w : Price) (q : Bool) (l : Label) (a : Ty) (v : Family a) :=
  if q then Neutral w l a v else Stable w a v

def Need (w : Price) (q : Bool) (a : Ty) (v : Family a) :=
  if q then Readable w a v else Stable w a v

def Align (w : Price) (r : Roles Γ) (e : Envs Γ) :=
  ∀ {b} (i : Var Γ b), Source w (r i) (b,none) b (fun p => e p i)

theorem extend_ok {r : Roles Γ} {e : Envs Γ} (h : Align w r e)
    {v : Family a} {q : Bool} (x : Source w q (a,none) a v) :
    Align w (more r q) (fun p => extend (v p) (e p)) := by
  intro b i
  cases i with
  | vz => exact x
  | vs i => exact h i

theorem source_app {b : Ty} {q : Bool} {l : Label} {f : Family (a ⇒ b)} {t : Family a}
    (hf : Source w q l (a ⇒ b) f) (ht : Need w q a t) :
    Source w q l b (fun p => f p (t p)) := by
  cases q with
  | true => exact neutral_app hf ht
  | false =>
    have z : Stable w (a ⇒ b) f := hf
    rw [Stable] at z
    exact z _ ht

theorem hit_zero (p : Mode) (d : Nat) : hit p d 0 = false := by
  cases p with
  | none => rfl
  | some k =>
    simp only [hit,decide_eq_false_iff_not]
    omega

theorem finish {i : Nat} {q : Bool} {l : Label}
    (d : Nat) (t : Mode → Tm Γ (.atom i)) (e : Envs Γ)
    (h : Source w q l (.atom i) (fun p => eval rigid (e p) (t p))) (wanted : Bool) :
    Need w wanted (.atom i)
      (fun p => eval rigid (e p) (replace p d (if q then w l else 0) (t p)).1) := by
  have out : Stable w (.atom i)
      (fun p => eval rigid (e p) (replace p d (if q then w l else 0) (t p)).1) := by
    cases q with
    | false => simpa only [replace, Bool.false_eq_true, ite_false, hit_zero] using
        (show Stable w (.atom i) (fun p => eval rigid (e p) (t p)) from h)
    | true =>
      apply change (l := l) (u := fun p => eval rigid (e p) (t p)) d h
      intro p ne
      simp only [replace,ite_true,ne,Bool.false_eq_true,ite_false]
  cases wanted with
  | false => exact out
  | true => exact (read_reflect w _).1 _ out

theorem cut_stable (t : Tm Γ a) (r : Roles Γ) (q : Bool) (d : Nat)
    (e : Envs Γ) (aligned : Align w r e) :
    (Long t → Need w q a (fun p => eval rigid (e p) (cut w p r q d t).1)) ∧
    (Head t → Source w (fixed r t) (label a (code t)) a
      (fun p => eval rigid (e p) (cut w p r false d t).2)) := by
  induction t generalizing q d with
  | var x =>
    constructor
    · intro l; cases l
      exact finish (w := w) (l := (_,none)) (q := r x) d (fun _ => .var x) e (aligned x) q
    · exact fun _ => aligned x
  | @con Γ a i =>
    constructor
    · intro l; cases l
      rename_i j _hj
      exact finish (w := w) (l := (.atom j,some i)) (i := j) (q := true) d
        (fun _ => .con i) e (const_head w (.atom j) i) q
    · exact fun _ => const_head w _ i
  | @app Γ a b f t ihf iht =>
    let u := fun p => Tm.app (cut w p r false d f).2
      (cut w p r (fixed r f) (d + below w r false f) t).1
    have z : Head (.app f t) → Source w (fixed r f) (label (a ⇒ b) (code f)) b
        (fun p => eval rigid (e p) (u p)) := by
      intro h
      cases h with
      | app hf ht =>
        exact source_app (f := fun p => eval rigid (e p) (cut w p r false d f).2)
          (t := fun p => eval rigid (e p)
            (cut w p r (fixed r f) (d + below w r false f) t).1)
          ((ihf r false d e aligned).2 hf)
          ((iht r _ _ e aligned).1 ht)
    refine ⟨?_,z⟩
    intro l
    cases l with
    | base h =>
      exact finish (w := w) (q := fixed r f) (l := label (a ⇒ _) (code f))
        (d + below w r false (.app f t)) u e (z h) q
  | @lam a Γ b t ih =>
    constructor
    · intro l
      cases l with
      | lam ht =>
        cases q with
        | false =>
          unfold Need
          simp only [Bool.false_eq_true,ite_false,Stable]
          intro x hx
          exact (ih (more r false) false d (fun p => extend (x p) (e p))
            (extend_ok aligned (v := x) (q := false) hx)).1 ht
        | true =>
          intro n
          let x : Family a := fun _ => (bridge a).up (fun _ => .var n)
          have z := (ih (more r true) true d (fun p => extend (x p) (e p))
            (extend_ok aligned (v := x) (q := true) (variable_head w a n))).1 ht
          simp only [Need,ite_true] at z
          obtain ⟨l,k,w⟩ := z (n+1)
          exact ⟨l,k,fun j hj => congrArg Code.lam (w j hj)⟩
    · intro h; cases h

end Matching.Tally
