import AdvRecipe

/-! # Removing a captured number from a successful test

A callback can carry an outer numeral into a register. One polynomial per
row will account for those captures. We only ask the polynomial to agree
with actual positive outputs below three. Before using a callback result
at y, multiply it by the square of its result at 1. If the answer is
small, every captured coordinate used by the polynomial already equals
1. We can therefore replace *all* captured coordinates by 1 together. -/

namespace Matching.Adversary.Direct

open Probe Arena Arena.Paths Arena.Code
open Probe.Level (one two big)
open Powers (Model count)
open Trim (C A)

variable {I J R : Type} {d n : Nat}

/-- Read from left to right. A large actual value imposes no condition. -/
def Agrees (x y : Level) := x = big ∨ x = y

theorem Agrees.refl (x : Level) : Agrees x x := .inr rfl

theorem Agrees.trans {a b c : Level} (p : Agrees a b) (q : Agrees b c) :
    Agrees a c := p.elim Or.inl (fun h => h.symm ▸ q)

theorem Agrees.add {a b c e : Level} (p : Agrees a b) (q : Agrees c e) :
    Agrees (a.add c) (b.add e) := by
  rcases p with rfl|rfl <;> rcases q with rfl|rfl
  · exact .inl rfl
  · exact .inl (by cases c <;> rfl)
  · exact .inl (by cases a <;> rfl)
  · exact .refl _

theorem Agrees.mul {a b c e : Level} (p : Agrees a b) (q : Agrees c e) :
    Agrees (a.mul c) (b.mul e) := by
  rcases p with rfl|rfl <;> rcases q with rfl|rfl
  · exact .inl rfl
  · exact .inl (by cases c <;> rfl)
  · exact .inl (by cases a <;> rfl)
  · exact .refl _

/-- Ordinary positive arithmetic in a single row. A circuit can also
use row-dependent gates. Those need a separate polynomial certificate. -/
inductive Poly : Port I → Prop where
  | fixed (a : Level) : Poly (fun _ => a)
  | input (i : I) : Poly (fun x => x i)
  | add {p q : Port I} : Poly p → Poly q → Poly (fun x => (p x).add (q x))
  | mul {p q : Port I} : Poly p → Poly q → Poly (fun x => (p x).mul (q x))

variable {p : Port I}

theorem Poly.plug (h : Poly p) {v : I → Port J} (k : ∀ i, Poly (v i)) :
    Poly (fun x => p (fun i => v i x)) := by
  induction h with
  | fixed a => exact .fixed a
  | input i => exact k i
  | add _ _ l r => exact l.add r
  | mul _ _ l r => exact l.mul r

theorem Poly.map (h : Poly p) {x y} (k : ∀ i, Agrees (x i) (y i)) : Agrees (p x) (p y) := by
  induction h with
  | fixed a => exact .refl a
  | input i => exact k i
  | add _ _ l r => exact l.add r
  | mul _ _ l r => exact l.mul r

/-- Every variable that can affect a polynomial evaluating to 1
has value 1 at that evaluation. No support set needs to be chosen. -/
theorem Poly.support (h : Poly p) {x y z : I → Level} (e : p x = one)
    (k : ∀ i, x i = one → y i = z i) : p y = p z := by
  induction h with
  | fixed => rfl
  | input i => exact k i e
  | @add u v _ _ _ _ =>
    have k : ∀ a b : Level, a.add b ≠ one := by intro a b; cases a <;> cases b <;> decide
    exact (k (u x) (v x) e).elim
  | mul _ _ l r =>
    obtain ⟨a,b⟩ := (mul_cold _ _).mp e
    exact congr (congrArg Level.mul (l a)) (r b)

abbrev extendBy (x : I → α) (y : J → α) := Sum.elim x y

def cold (p : Port (I ⊕ J)) : Port J := fun y => p (extendBy (fun _ => one) y)

theorem Poly.specialize {p : Port (I ⊕ J)} (h : Poly p) : Poly (cold p) := by
  apply h.plug (v := fun i x => extendBy (fun _ => one) x i)
  intro i
  cases i with
  | inl => exact .fixed _
  | inr j => exact .input j

theorem Poly.freeze {p : Port (I ⊕ J)} (h : Poly p) {z : I → Level}
    (e : p (extendBy z (fun _ => one)) = one) (y : J → Level) :
    p (extendBy z y) = cold p y := by
  apply h.support e
  intro i
  cases i with
  | inl => exact fun a => a
  | inr => exact fun _ => rfl

def Near (x : Level) (v : Model C) := ∃ i : Pos, v = count i.val ∧ Agrees (grade i) x

theorem exactNear {x v} (h : Means x v) : Near x v := by
  obtain ⟨i,e,rfl⟩ := h
  exact ⟨i,e,.refl _⟩

theorem Near.weaken {x y v} (h : Near x v) (p : Agrees x y) : Near y v := by
  obtain ⟨i,e,k⟩ := h
  exact ⟨i,e,k.trans p⟩

theorem Near.mul {x y v w} (h : Near x v) (k : Near y w) :
    Near (x.mul y) (mult v w) := by
  obtain ⟨i,rfl,a⟩ := h
  obtain ⟨j,rfl,b⟩ := k
  exact (exactNear ((Means.id i).mul (Means.id j))).weaken (a.mul b)

def square (f : Model A) : Model A := fun x =>
  mult (mult (f (count 1)) (f (count 1))) (f x)

theorem square_near {p : Port (I ⊕ Unit)} (h : Poly p) {z : I → Level}
    {f : Model A} (q : ∀ i : Pos, Near (p (extendBy z (fun _ => grade i))) (f (count i.val)))
    (i : Pos) : Near (cold p (fun _ => grade i)) (square f (count i.val)) := by
  obtain ⟨j,e,a⟩ := q (number one)
  obtain ⟨k,u,b⟩ := q i
  unfold square
  change f (count 1) = count j.val at e
  rw [e,u]
  apply (exactNear (((Means.id j).mul (Means.id j)).mul (Means.id k))).weaken
  cases hj : grade j with
  | one =>
    rw [hj] at a
    have t : p (extendBy z (fun _ => one)) = one :=
      (a.resolve_left (by decide)).symm
    rw [h.freeze t] at b
    cases g : grade k <;> rw [g] at b <;> exact b
  | two => exact .inl (by cases grade k <;> rfl)
  | big => exact .inl (by cases grade k <;> rfl)

/-- One gate circuit for all rows, plus ordinary arithmetic in each row. -/
structure FormulaOk (B : Board (Fin d)) (v : Formula (Row (Fin d) n) I) : Prop where
  circuit : Circuit (Gate B) v
  poly : ∀ r, Poly (v r)

variable {B : Board (Fin d)} {v : Formula (Row (Fin d) n) I}

theorem FormulaOk.input (i : I) :
    FormulaOk (n := n) B (fun _ (x : I → Level) => x i) :=
  ⟨.input i,fun _ => .input i⟩

theorem FormulaOk.fixed (a : Level) : FormulaOk (n := n) (I := I) B (fun _ _ => a) :=
  ⟨.fixed a,fun _ => .fixed a⟩

theorem FormulaOk.plug (h : FormulaOk B v) {w : I → Formula (Row (Fin d) n) J}
    (k : ∀ i, FormulaOk B (w i)) : FormulaOk B (fun r x => v r (fun i => w i r x)) :=
  ⟨h.circuit.plug w (fun i => (k i).circuit),
    fun r => (h.poly r).plug (v := fun i => w i r) (fun i => (k i).poly r)⟩

theorem FormulaOk.specialize {v : Formula (Row (Fin d) n) (I ⊕ J)} (h : FormulaOk B v) :
    FormulaOk B (fun r => cold (v r)) := by
  apply h.plug (w := fun i _ x => extendBy (fun _ => one) x i)
  intro i
  cases i with
  | inl => exact .fixed _
  | inr j => exact .input j

theorem literal_ok (B : Board (Fin d)) (i : Name n) : FormulaOk B (literal i) := by
  refine ⟨mask_circuit B i,fun r => ?_⟩
  unfold literal port
  induction List.finRange d with
  | nil => exact .fixed _
  | cons j _ ih =>
    apply Poly.mul _ ih
    unfold select
    by_cases e : bit r.mode (r.slots i) j
    · simp only [e,ite_true]
      exact .input _
    · simp only [e]
      exact .fixed _

/-! Evaluate the same recipe twice. The first interpretation remembers
all ambient inputs. The second one sets them to one. -/

variable {D : Type}

abbrev Registers (I D : Type) := Port (I ⊕ D)
abbrev Callback (I D : Type) := D × D → Port (I ⊕ Unit)

def atEnv (p : Registers I D) (z : I → Level) : Port D := fun x => p (extendBy z x)

def unroll (p : Port (I ⊕ Unit)) (z : I → Level) : Wire :=
  fun x => p (extendBy z (fun _ => x))

def raw (s t : Registers I D) (u : Callback I D) (p : Recipe D) : Port (I ⊕ Unit) :=
  fun x => use (levels (atEnv s (x ∘ .inl)) (atEnv t (x ∘ .inl))
    (fun i => unroll (u i) (x ∘ .inl))) (x (.inr ())) p

theorem Poly.insert {p : Registers I D} (a : Poly p) {w : D → Port (I ⊕ Unit)}
    (k : ∀ i, Poly (w i)) : Poly (fun x => atEnv p (x ∘ .inl) (fun i => w i x)) := by
  apply a.plug (v := fun i x => extendBy (x ∘ .inl) (fun j => w j x) i)
  intro i
  cases i with
  | inl j => exact .input (Sum.inl j)
  | inr j => exact k j

theorem raw_poly {s t : Registers I D} {u : Callback I D}
    (h : Poly s) (k : Poly t) (j : ∀ i, Poly (u i)) (p : Recipe D) : Poly (raw s t u p) := by
  induction p with
  | seed => exact .input (Sum.inr ())
  | unit => exact .fixed one
  | double => exact .fixed two
  | mul _ _ a b => exact a.mul b
  | left f ih => exact h.insert (w := fun i => raw s t u (f i)) ih
  | right f ih => exact k.insert (w := fun i => raw s t u (f i)) ih
  | child i p ih => exact (j i).insert (w := fun _ => raw s t u p) (fun _ => ih)

def ReadsAt (s : Registers I (Fin d)) (z : I → Level) (v : State d) :=
  ∀ x : Fin d → Pos, Near (atEnv s z (grades x)) (offer v (counts x))

def ActsAt (s : Port (I ⊕ Unit)) (z : I → Level) (v : Model A) :=
  ∀ i : Pos, Near (unroll s z (grade i)) (v (count i.val))

theorem ReadsAt.map {s : Registers I (Fin d)} {z v} (h : ReadsAt s z v) (p : Poly s)
    {x y} (k : ∀ i, Near (x i) (y i)) : Near (atEnv s z x) (offer v y) := by
  let w := fun i => Classical.choose (k i)
  have a : y = counts w := funext fun i => (Classical.choose_spec (k i)).1
  rw [a]
  apply (h w).weaken
  apply p.map
  intro i
  cases i with
  | inl => exact .refl _
  | inr j => exact (Classical.choose_spec (k j)).2

theorem ActsAt.map {s : Port (I ⊕ Unit)} {z v} (h : ActsAt s z v) (p : Poly s)
    {x y} (k : Near x y) : Near (unroll s z x) (v y) := by
  obtain ⟨i,rfl,a⟩ := k
  apply (h i).weaken
  apply p.map
  intro j
  cases j with
  | inl => exact .refl _
  | inr => exact a

theorem protected_use {s t : Registers I (Fin d)} {u : Callback I (Fin d)}
    {v w : State d} {f : Replies d} {z : I → Level}
    (a : Poly s) (b : Poly t) (c : ∀ i, Poly (u i))
    (h : ReadsAt s z v) (k : ReadsAt t z w) (j : ∀ i, ActsAt (u i) z (f i))
    (p : Recipe (Fin d)) (x : Pos) :
    Near (cold (raw s t u p) (fun _ => grade x))
      (square (fun y => use (arithmetic v w f) y p) (count x.val)) := by
  apply square_near (raw_poly a b c p) (z := z)
  have r : Related Near (levels (atEnv s z) (atEnv t z) (fun i => unroll (u i) z))
      (arithmetic v w f) :=
    ⟨exactNear Means.unit,exactNear Means.double,Near.mul,h.map a,k.map b,
      fun i => (j i).map (c i)⟩
  exact fun i => r.use (exactNear (Means.id i)) p

/-! The old gate theorem can now be used without any ambient parameters.
The child circuit is uniform in the two freshly supplied registers. -/

structure Admitted (B : Board (Fin d)) (w : Wires (Fin d) n) : Prop where
  gate : Gate B w
  poly : ∀ r, Poly (I := Unit) (fun x => w r (x ()))

def frozen (s : Formula R (I ⊕ J)) : Formula R J := fun r => cold (s r)

def wires (s : Formula (Row D n) (I ⊕ Unit)) : Wires D n := fun r => diag (cold (s r))

def idle (I D : Type) : Callback I D := fun _ x => x (.inr ())

abbrev Regs (d n : Nat) (I : Type) := Formula (Row (Fin d) n) (I ⊕ Fin d)
abbrev ChildMap (d n : Nat) (I : Type) := Formula (Row (Fin d) (n+2)) (I ⊕ Unit)

variable {s t : Regs d n I} {u : ChildMap d n I}

theorem admit_stop (T : Triple (Fin d)) (h : FormulaOk B s) :
    Admitted B (stop B (frozen s)) := by
  refine ⟨stop_gate T h.specialize.circuit,fun r => ?_⟩
  let p := Arena.Code.finish B r.mode
  have a := (raw_poly (h.poly r) (h.poly r)
    (u := idle _ _) (fun _ => .input (Sum.inr ())) p).specialize
  have e : cold (raw (s r) (s r) (idle _ _) p) =
      (fun x : Unit → Level => stop B (frozen s) r (x ())) := by
    funext x
    exact finish_eq (s := cold (s r)) (t := cold (s r)) (w := fun _ => id) (x := x ()) B _
  exact e ▸ a

theorem admit_step (P : Palette (Fin d)) (a : Act) (h : FormulaOk B s)
    (k : FormulaOk B t) (j : FormulaOk B u) :
    Admitted B (step B P a (frozen s) (frozen t) (wires u)) := by
  refine ⟨step_gate P a h.specialize.circuit k.specialize.circuit
    (diag_gate j.specialize.circuit),fun r => ?_⟩
  let p := visit B P a r.mode
  have b := (raw_poly (h.poly r) (k.poly r)
    (u := fun i => u (more r i)) (fun i => j.poly _) p).specialize
  have e : cold (raw (s r) (t r) (fun i => u (more r i)) p) =
      (fun x : Unit → Level => step B P a (frozen s) (frozen t) (wires u) r (x ())) := by
    funext x
    exact visit_eq (s := cold (s r)) (t := cold (t r)) (w := children (wires u) r)
      (x := x ()) B P a _
  exact e ▸ b

def finishAt (B : Board (Fin d)) (m : Mode (Fin d)) (v : State d) : Model A :=
  square (fun x => use (arithmetic v v (fun _ => id)) x (Arena.Code.finish B m))

def visitAt (B : Board (Fin d)) (P : Palette (Fin d)) (a : Act)
    (m : Mode (Fin d)) (v w : State d) (f : Replies d) : Model A :=
  square (fun x => use (arithmetic v w f) x (visit B P a m))

theorem finish_near (h : FormulaOk B s) {r z v} (l : ReadsAt (s r) z v) (x : Pos) :
    Near (stop B (frozen s) r (grade x)) (finishAt B r.mode v (count x.val)) := by
  have w : ∀ i, ActsAt (idle I (Fin d) i) z id :=
    fun _ y => exactNear (Means.id y)
  unfold stop
  rw [← finish_eq (t := cold (s r)) (w := fun _ => id)]
  exact protected_use (h.poly r) (h.poly r) (u := idle _ _)
    (fun _ => .input (Sum.inr ())) l l w (Arena.Code.finish B r.mode) x

theorem visit_near (P : Palette (Fin d)) (a : Act)
    (h : FormulaOk B s) (k : FormulaOk B t) (j : FormulaOk B u)
    {r z v w f} (l : ReadsAt (s r) z v) (m : ReadsAt (t r) z w)
    (q : ∀ i, ActsAt (u (more r i)) z (f i)) (x : Pos) :
    Near (step B P a (frozen s) (frozen t) (wires u) r (grade x))
      (visitAt B P a r.mode v w f (count x.val)) := by
  unfold step
  rw [← visit_eq]
  exact protected_use (h.poly r) (k.poly r) (u := fun i => u (more r i))
    (fun i => j.poly _) l m q (visit B P a r.mode) x

end Matching.Adversary.Direct
