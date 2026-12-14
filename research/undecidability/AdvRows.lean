import AdvCounter
import Interpolation
import CellDecision

/-! # Variable arity, open tests and reconstruction for leaf goals -/

/-! Variable-arity selectors in the repository's typed language.
The arguments are indexed in application order. -/
namespace Matching.Adversary

variable {Γ Δ : Ctx} {a : Ty} {i n : Nat} {D : Nat → Type}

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

/-! A finite list of open interpolation tests on one common body.
Each row can have its own rigid context. Close that context under
lambdas before packing rows, so the witness cannot use the test names. -/
namespace Matching.Adversary

open Interpolation (domains close feed feed_sub)

variable {Γ Δ Θ : Ctx} {a b : Ty} {i : Nat}

structure Row (Γ : Ctx) (i : Nat) where
  {ctx : Ctx}
  give : Sub Γ ctx
  goal : Tm ctx (O i)

def Row.pass (q : Row Γ i) (t : Tm Γ (O i)) :=
  Conv (sub q.give t) q.goal

def HasBody (qs : List (Row Γ i)) :=
  ∃ t, ∀ q ∈ qs, q.pass t

def leafRows (qs : List (Row Γ i)) :=
  qs.all (fun q => Cellular.terminal (nf q.goal))

def wrap : (Δ : Ctx) → {Γ : Ctx} → {a : Ty} → Tm (Δ ++ Γ) a → Tm Γ (domains Δ a)
  | [], _, _, t => t
  | _ :: Δ, _, _, t => wrap Δ (.lam t)

def under : (Δ : Ctx) → Sub Γ Θ → Sub (Δ ++ Γ) (Δ ++ Θ)
  | [], σ => σ
  | _ :: Δ, σ => slift (under Δ σ)

theorem wrap_sub (σ : Sub Γ Θ) (t : Tm (Δ ++ Γ) a) :
    sub σ (wrap Δ t) = wrap Δ (sub (under Δ σ) t) := by
  induction Δ generalizing a with
  | nil => rfl
  | cons b Δ ih => exact ih (.lam t)

def left : {Δ : Ctx} → (Γ : Ctx) → Ren Δ (Δ ++ Γ)
  | _ :: _, _, _, .vz => .vz
  | _ :: _, Γ, _, .vs x => .vs (left Γ x)

def right : (Δ : Ctx) → Ren Γ (Δ ++ Γ)
  | [], _, x => x
  | _ :: Δ, _, x => .vs (right Δ x)

theorem under_left (σ : Sub Γ Θ) (x : Var Δ a) :
    under Δ σ (left Γ x) = .var (left Θ x) := by
  induction x with
  | vz => rfl
  | vs x ih => rw [left,under,slift,ih]; rfl

theorem under_right (Δ : Ctx) (σ : Sub Γ Θ) (x : Var Γ a) :
    under Δ σ (right Δ x) = ren (right Δ) (σ x) := by
  induction Δ with
  | nil => exact (ren_id _).symm
  | cons b Δ ih => rw [right,under,slift,ih,ren_ren]; rfl

def wrapEmpty (Δ : Ctx) (t : Tm Δ a) : Tm [] (domains Δ a) := wrap Δ (ren (left []) t)

theorem wrapEmpty_close (t : Tm Δ a) : wrapEmpty Δ t = close t := by
  induction Δ generalizing a with
  | nil =>
    have h : @left [] [] = (fun _ x => x) := by funext _ x; cases x
    simp only [wrapEmpty,wrap,close,h,ren_id]
    rfl
  | cons b Δ ih =>
    erw [close,← ih]
    simp only [wrapEmpty,wrap,ren]
    have h : @left (b :: Δ) [] = @rlift Δ (Δ ++ []) b (left []) := by
      funext _ x; cases x <;> rfl
    rw [h]

theorem close_eq {s t : Tm Δ a} : Conv (close s) (close t) ↔ Conv s t := by
  induction Δ generalizing a with
  | nil => exact Iff.rfl
  | cons b Δ ih =>
    erw [close,close,ih,conv_iff,Cellular.nf_lam,Cellular.nf_lam,Code.lam.injEq,conv_iff]

theorem close_leaf (t : Tm Δ a) :
    Cellular.terminal (nf (close t)) = Cellular.terminal (nf t) := by
  induction Δ generalizing a with
  | nil => rfl
  | cons b Δ ih => erw [close,ih,Cellular.nf_lam,Cellular.terminal]

theorem feed_close_open (t : Tm Γ a) (σ : Sub Γ Δ) :
    Conv (feed σ (sub empty (close t))) (sub σ t) := by
  induction Γ generalizing a with
  | nil =>
    rw [empty_unique σ empty]
    exact .refl _
  | cons b Γ ih =>
    let τ : Sub Γ Δ := fun x => σ (.vs x)
    have p := Conv.app (ih (.lam t) τ) (Conv.refl (σ .vz))
    refine p.trans ((Conv.beta (sub (slift τ) t) _).trans ?_)
    rw [sub_sub]
    have eq : (fun {c} (x : Var (b :: Γ) c) =>
        sub (single (σ .vz)) (slift τ x)) = @σ := by
      funext _ x
      cases x with
      | vz => rfl
      | vs x => rw [slift,sub_ren]; exact sub_id _
    rw [eq]
    exact .refl _

abbrev X (Γ : Ctx) (i : Nat) := domains Γ (O i)

def Row.probe (q : Row Γ i) : Tm [X Γ i] (domains q.ctx (O i)) :=
  wrap q.ctx (feed (fun x => ren (left [X Γ i]) (q.give x)) (.var (right q.ctx .vz)))

def openX (x : Tm [] (X Γ i)) : Tm Γ (O i) := feed vars (sub empty x)

theorem probe_sub (q : Row Γ i) (σ : Sub [X Γ i] []) :
    sub σ q.probe = close (sub q.give (openX (σ .vz))) := by
  rw [Row.probe,wrap_sub,feed_sub,sub,under_right,← wrapEmpty_close]
  unfold wrapEmpty openX
  have w : (fun {a} (x : Var Γ a) =>
      sub (under q.ctx σ) (ren (left [X Γ i]) (q.give x))) =
      (fun {a} (x : Var Γ a) => ren (left []) (q.give x)) := by
    funext _ x
    rw [sub_ren]
    have e : (fun {a} (j : Var q.ctx a) =>
        under q.ctx σ (left [X Γ i] j)) = @Live.asSub _ _ (left []) := by
      funext _ j; exact under_left σ j
    rw [e,Live.as_ren]
  rw [w,feed_sub,sub_sub,empty_unique (fun x => sub q.give (empty x)) empty]
  have f (t : Tm q.ctx (O i)) : ren (left []) t = sub (Live.asSub (left [])) t :=
    (Live.as_ren _ _).symm
  rw [f,feed_sub,sub_sub]
  have g : (fun {a} (j : Var Γ a) => sub (Live.asSub (left [])) (sub q.give (vars j))) =
      (fun {a} (j : Var Γ a) => ren (left []) (q.give j)) := by
    funext _ j; simp only [vars,sub,Live.as_ren]
  rw [g,empty_unique (fun x => sub (Live.asSub (left [])) (empty x)) (Live.asSub (right q.ctx)),
    Live.as_ren]

def lhs : List (Row Γ i) → Tm [X Γ i] (O i)
  | [] => .con 0
  | q :: qs => consTest q.probe (lhs qs)

def rhs : List (Row Γ i) → Tm [] (O i)
  | [] => .con 0
  | q :: qs => consTest (close q.goal) (rhs qs)

def problem (qs : List (Row Γ i)) : Problem :=
  ⟨[X Γ i], O i, lhs qs, rhs qs⟩

theorem packTests (qs : List (Row Γ i)) (σ : Sub [X Γ i] []) :
    Conv (sub σ (lhs qs)) (rhs qs) ↔ ∀ q ∈ qs, q.pass (openX (σ .vz)) := by
  induction qs with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => .refl _⟩
  | cons q qs ih =>
    change Conv (consTest (sub σ q.probe) (sub σ (lhs qs)))
      (consTest (close q.goal) (rhs qs)) ↔ _
    rw [cons_eq,probe_sub,close_eq,ih]
    simp [Row.pass]

theorem packed (qs : List (Row Γ i)) : Solvable (problem qs) ↔ HasBody qs := by
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨_,(packTests qs σ).mp h⟩
  · rintro ⟨t,h⟩
    refine ⟨push (close t) empty,(packTests qs _).mpr ?_⟩
    intro q m
    have e : Conv (openX (close t)) t := by
      have p := feed_close_open t (Δ := Γ) vars
      rw [sub_id] at p
      exact p
    exact (e.subst q.give).trans (h q m)

theorem shells (qs : List (Row Γ i)) (l : leafRows qs = true) :
    Cellular.shells (problem qs) = true := by
  change Cellular.fits 1 (nf (lhs qs)) (nf (rhs qs)) true = true
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp (show
      (Cellular.terminal (nf q.goal) && leafRows qs) = true from l)
    have c := Cellular.all_leaves 1 (nf q.probe) (nf (close q.goal)) ((close_leaf _).trans a)
    rw [lhs,rhs,cons_code,cons_code]
    simp only [Cellular.fits,Cellular.terminal,decide_true,Bool.false_and,
      Bool.true_and,Bool.false_or,Bool.and_true,c,ih b]

def decideLeaves (qs : List (Row Γ i)) := Cellular.solve (problem qs)

theorem leaves_iff (qs : List (Row Γ i)) (l : leafRows qs = true) :
    decideLeaves qs = true ↔ HasBody qs :=
  (Cellular.solve_iff (shells qs l)).trans (packed qs)

end Matching.Adversary

/-! Read the distinguished parameter once at most. The outer copy of
the body checks whether it was needed. This preserves ALL observations
in the cellular bit model, including on non-selector inputs to the
original typed problem. -/
namespace Matching.Adversary

open Cellular (Bits Real V D Le Imp Related Env raw value paint Selects)

variable {Γ Δ : Ctx} {a : Ty} {i n : Nat}

abbrev Body (Γ : Ctx) (i n : Nat) := Tm (K i n :: Γ) (O i)

def put (z : Tm (a :: Γ) a) : Sub (a :: Γ) (a :: Γ) :=
  push z (fun x => .var (.vs x))

def copy (t : Body Γ i n) : Body Γ i n :=
  args (.var .vz) (fun j => sub (put (proj i j)) t)

def rebuild (t : Body Γ i n) : Body Γ i n :=
  sub (put (ignore n (copy t))) t

theorem routed {W : Type} {R : (W → Bool) → Prop} {f : W → V (K i n)}
    (h : Cellular.Route R (K i n) f) (v : Fin n → W → Bool) (p : ∀ j, R (v j)) :
    R (fun w => run (D := Bits) (i := i) (n := n) (f w) (fun j => v j w)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact ih (f := fun w => f w (v 0 w)) (h (v 0) (p 0)) (fun j => v j.succ) (fun j => p j.succ)

theorem choose {f : V (K i n)} (p : Real (K i n) f) :
    Selects (I := Fin n) (run (D := Bits) (i := i) (n := n) f) :=
  routed (f := fun _ => f) (p.routed Cellular.constants)
    (fun j w => w j) Cellular.coordinates

theorem upper {f g : V (K i n)} (h : ∀ x, run (D := Bits) (i := i) (n := n) g x = true) :
    Le i (K i n) f g := by
  induction n with
  | zero => exact fun _ _ => h Fin.elim0
  | succ n ih =>
    intro u v _
    exact ih fun x => h (fun j => Fin.cases (motive := fun _ => Bool) v.val x j)

theorem lower {f g : V (K i n)} (h : ∀ x, run (D := Bits) (i := i) (n := n) f x = false) :
    Le i (K i n) f g := by
  induction n with
  | zero => exact fun _ p => False.elim (Bool.false_ne_true ((h Fin.elim0).symm.trans p))
  | succ n ih =>
    intro u v _
    exact ih fun x => h (fun j => Fin.cases (motive := fun _ => Bool) u.val x j)

theorem put_value (c : Cellular.Color) (e : Env (K i n :: Γ))
    (t : Body Γ i n) (z : Tm (K i n :: Γ) (K i n)) :
    value c (sub (put z) t) e =
      value c t (Cellular.add (Cellular.give c z e) (Cellular.tail e)) := by
  rw [value,value,eval_sub]
  congr 1
  funext _ x
  cases x <;> rfl

theorem same_bits (c : Cellular.Color) (e : Env (K i n :: Γ)) (t : Body Γ i n) :
    value c (rebuild t) e = value c t e := by
  let z := ignore n (copy t)
  let d := Cellular.give c z e
  have constZ (x : Fin n → Bool) :
      run (D := Bits) (i := i) (n := n) d.val x = value c (copy t) e :=
    read_ignore _ _ _
  have move : value c (rebuild t) e =
      value c t (Cellular.add d (Cellular.tail e)) := put_value _ _ _ _
  rw [move]
  rcases choose (e .vz).property with ⟨b,h⟩ | ⟨j,h⟩
  · have eq : d = e .vz := by
      apply Subtype.ext
      apply run_ext (i := i) (n := n)
      intro x
      rw [constZ,h]
      unfold copy value
      rw [eval_args]
      exact h _
    rw [eq,Cellular.split]
  · have sel : Cellular.give c (proj i j) e = e .vz := by
      apply Subtype.ext
      apply run_ext (i := i) (n := n)
      intro x
      rw [h]
      exact read_proj _ _ _
    have pick : value c (copy t) e = value c t e := by
      unfold copy value
      rw [eval_args]
      refine (h _).trans ?_
      change value c (sub (put (proj i j)) t) e = _
      rw [put_value,sel,Cellular.split]
      rfl
    have top : Related i (Cellular.tail e) (Cellular.tail e) :=
      fun j => (e (.vs j)).property.self _
    cases b : value c t e with
    | true =>
      have y : Le i (K i n) (e .vz).val d.val :=
        upper (fun x => (constZ x).trans (pick.trans b))
      have p := Cellular.same c i t _ _ (Cellular.raise (x := e .vz) (y := d) top y)
      rw [Cellular.split] at p
      exact p rfl b
    | false =>
      have y : Le i (K i n) d.val (e .vz).val :=
        lower (fun x => (constZ x).trans (pick.trans b))
      have p := Cellular.same c i t _ _ (Cellular.raise (x := d) (y := e .vz) top y)
      rw [Cellular.split] at p
      exact Bool.eq_false_iff.mpr (fun m => Bool.false_ne_true (b.symm.trans (p rfl m)))

theorem preserves (t : Body Γ i n) : Cellular.Tracks t (rebuild t) := by
  intro j c e f h
  rw [same_bits]
  exact Cellular.same c j t e f h

theorem leaf_pass (t : Body Γ i n) (q : Row (K i n :: Γ) i)
    (l : Cellular.terminal (nf q.goal) = true) (h : q.pass t) : q.pass (rebuild t) := by
  have r : Cellular.Tracks (sub q.give t) (sub q.give (rebuild t)) := by
    intro j c e f p
    rw [value,value,eval_sub,eval_sub]
    exact preserves t j c (fun x => Cellular.give c (q.give x) e)
      (fun x => Cellular.give c (q.give x) f) (fun x => Cellular.same c j _ e f p)
  have a := Conv.same_nf h
  exact conv_iff.mpr ((Cellular.observed _ _ r (by rwa [a])).symm.trans a)

end Matching.Adversary
