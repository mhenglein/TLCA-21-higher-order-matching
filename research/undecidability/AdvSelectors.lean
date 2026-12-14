import Interpolation

/-! Variable-arity selectors in the repository's typed language.
The arguments are indexed in application order. -/
namespace Matching.Adversary

variable {Γ Δ : Ctx} {a : Ty} {i n : Nat} {D : Nat → Type}

abbrev O (i : Nat) := Ty.atom i

def K (i : Nat) : Nat → Ty
  | 0 => O i
  | n+1 => O i ⇒ K i n

def args : {n : Nat} → Tm Γ (K i n) → (Fin n → Tm Γ (O i)) → Tm Γ (O i)
  | 0, f, _ => f
  | n+1, f, x => args (n := n) (.app f (x 0)) (fun j => x j.succ)

def run : {n : Nat} → Val D (K i n) → (Fin n → D i) → D i
  | 0, f, _ => f
  | n+1, f, x => run (n := n) (f (x 0)) (fun j => x j.succ)

theorem run_ext {f g : Val D (K i n)}
    (h : ∀ x, run (D := D) (i := i) (n := n) f x = run (D := D) (i := i) (n := n) g x) : f = g := by
  induction n with
  | zero => exact h Fin.elim0
  | succ n ih =>
    funext s
    exact ih fun x => h (fun j => Fin.cases (motive := fun _ => D i) s x j)

theorem eval_args {C : Constants D} (f : Tm Γ (K i n)) (x : Fin n → Tm Γ (O i)) (e : Assignment D Γ) :
    eval C e (args f x) = run (D := D) (i := i) (n := n) (eval C e f) (fun j => eval C e (x j)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (.app f (x 0)) (fun j => x j.succ)

theorem args_sub (f : Tm Γ (K i n)) (x : Fin n → Tm Γ (O i)) (σ : Sub Γ Δ) :
    sub σ (args f x) = args (sub σ f) (fun j => sub σ (x j)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (.app f (x 0)) (fun j => x j.succ)

theorem args_congr {f g : Tm Γ (K i n)} {x y : Fin n → Tm Γ (O i)}
    (h : Conv f g) (p : ∀ j, Conv (x j) (y j)) : Conv (args f x) (args g y) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (.app h (p 0)) (fun j => p j.succ)

def block (i : Nat) : Nat → Ctx → Ctx
  | 0, Γ => Γ
  | n+1, Γ => block i n (O i :: Γ)

def weaken (i : Nat) : (n : Nat) → {Γ : Ctx} → Ren Γ (block i n Γ)
  | 0, _, _, j => j
  | n+1, _, _, j => weaken i n (.vs j)

def atSlot (i : Nat) : (n : Nat) → {Γ : Ctx} → Fin n → Var (block i n Γ) (O i)
  | 0, _, j => Fin.elim0 j
  | n+1, _, j => Fin.cases (weaken i n .vz) (atSlot i n) j

def abstractN : {n : Nat} → {Γ : Ctx} → Tm (block i n Γ) (O i) → Tm Γ (K i n)
  | 0, _, t => t
  | n+1, _, t => .lam (abstractN (n := n) t)

def insertN : {n : Nat} → {Γ : Ctx} → Assignment D Γ →
    (Fin n → D i) → Assignment D (block i n Γ)
  | 0, _, e, _ => e
  | n+1, _, e, x => insertN (n := n) (extend (D := D) (a := O i) (x 0) e) (fun j => x j.succ)

theorem old (e : Assignment D Γ) (x : Fin n → D i) (j : Var Γ a) :
    insertN (i := i) e x (weaken i n j) = e j := by
  induction n generalizing Γ with
  | zero => rfl
  | succ n ih => exact ih (extend (D := D) (a := O i) (x 0) e) (fun k => x k.succ) (.vs j)

theorem slot (e : Assignment D Γ) (x : Fin n → D i) (j : Fin n) :
    insertN (i := i) e x (atSlot i n j) = x j := by
  induction n generalizing Γ with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero => exact old (i := i) (extend (D := D) (a := O i) (x 0) e) (fun k : Fin n => x k.succ) .vz
    | succ j => exact ih (extend (D := D) (a := O i) (x 0) e) (fun k => x k.succ) j

theorem eval_abstract {C : Constants D} (t : Tm (block i n Γ) (O i)) (e : Assignment D Γ) (x : Fin n → D i) :
    run (D := D) (i := i) (n := n) (eval C e (abstractN t)) x =
    eval C (insertN (i := i) e x) t := by
  induction n generalizing Γ with
  | zero => rfl
  | succ n ih => exact ih t (extend (D := D) (a := O i) (x 0) e) (fun k => x k.succ)

def proj (i : Nat) (j : Fin n) : Tm Γ (K i n) :=
  abstractN (.var (atSlot i n j))

def ignore (n : Nat) (s : Tm Γ (O i)) : Tm Γ (K i n) :=
  abstractN (ren (weaken i n) s)

theorem read_proj {C : Constants D} (e : Assignment D Γ) (x : Fin n → D i) (j : Fin n) :
    run (D := D) (i := i) (n := n) (eval C e (proj i j)) x = x j := by
  rw [proj,eval_abstract,eval,slot]

theorem read_ignore {C : Constants D} (e : Assignment D Γ) (x : Fin n → D i) (s : Tm Γ (O i)) :
    run (D := D) (i := i) (n := n) (eval C e (ignore n s)) x = eval C e s := by
  rw [ignore,eval_abstract,eval_ren]
  congr 1
  funext _ j
  exact old (i := i) e x j

theorem by_eval {s t : Tm Γ a} (h : ∀ e, eval rigid e s = eval rigid e t) : Conv s t :=
  conv_iff.mpr (by rw [nf,nf,h])

theorem proj_args (j : Fin n) (x : Fin n → Tm Γ (O i)) :
    Conv (args (proj i j) x) (x j) := by
  apply by_eval
  intro e
  erw [eval_args,read_proj]

theorem ignore_args (s : Tm Γ (O i)) (x : Fin n → Tm Γ (O i)) :
    Conv (args (ignore n s) x) s := by
  apply by_eval
  intro e
  erw [eval_args,read_ignore]

theorem sub_proj (σ : Sub Γ Δ) (j : Fin n) :
    Conv (sub σ (proj i j)) (proj i j) := by
  apply by_eval
  intro e
  rw [eval_sub]
  apply run_ext (i := i) (n := n)
  intro x
  rw [read_proj,read_proj]

end Matching.Adversary
