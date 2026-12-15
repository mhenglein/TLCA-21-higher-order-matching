import AdvTraceWord

/-! # Recognizing iteration and counting up to three -/

/-! Pointwise data in the numerical proof must be definable. Outside
the closed world we allow one unary successor and one zero endpoint.
There is no quantification over arbitrary set-theoretic numerals. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark nil Counts up power count)
open Trace (Bits Word Base Ops emit insert Ground endAt)
variable {a b : Ty} {Γ : Ctx} {J : Type}

def realizes (e : Assignment Counts Γ) (v : Model a) :=
  ∃ t : Tm Γ a, eval dark e t = v

def actual : Assignment Counts [o,U] :=
  extend (D := Counts) (a := o) (some 0) (extend (D := Counts) (a := U) up nil)

def regular (a : Ty) (v : Model a) := realizes actual v
def closed (a : Ty) (v : Model a) := realizes nil v

theorem realizes.app {e : Assignment Counts Γ} {f : Model (a ⇒ b)} {x : Model a}
    (h : realizes e f) (p : realizes e x) : realizes e (f x) := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨u,rfl⟩ := p
  exact ⟨.app t u,rfl⟩

theorem closed_regular {v : Model a} (h : closed a v) : regular a v := by
  obtain ⟨t,rfl⟩ := h
  refine ⟨sub empty t,?_⟩
  rw [eval_sub]
  congr 1
  funext _ i
  cases i

theorem regular_ground (v : Base) : regular o v := by
  cases v with
  | none => exact ⟨.con 0,rfl⟩
  | some n =>
    induction n with
    | zero => exact ⟨.var .vz,rfl⟩
    | succ n ih =>
      obtain ⟨t,h⟩ := ih
      exact ⟨.app (.var (.vs .vz)) t,congrArg up h⟩

theorem count_closed (n : Nat) : closed C (count n) :=
  ⟨Powers.numeral n,funext fun f => funext (Powers.eval_numeral dark nil n f)⟩

def symbols (f : Base → Base) : Ops := insert f (fun _ => up)

theorem zero_before (s : Bits J) (w : Word J) (v : Base)
    (h : emit s (symbols id) w v = some 0) : v = some 0 := by
  induction w generalizing v with
  | empty => exact h
  | letter i =>
    cases i with
    | zero => exact h
    | succ i =>
      change up v = some 0 at h
      cases v <;> cases h
  | seq _ _ p q => exact q _ (p _ h)
  | gate i w k =>
    rw [emit] at h
    split at h
    · exact k _ h
    · exact h

theorem power_sum (f : Base → Base) (n m : Nat) (v : Base) :
    power f n (power f m v) = power f (n+m) v := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [power,ih,Nat.succ_add,power]

theorem free_iterator (s : Bits J) (w : Word J)
    (h : emit s (symbols id) w (some 0) = some 0) :
    ∃ n, ∀ f x, emit s (symbols f) w x = power f n x := by
  induction w with
  | empty => exact ⟨0,fun _ _ => rfl⟩
  | letter i =>
    cases i with
    | zero => exact ⟨1,fun _ _ => rfl⟩
    | succ i => cases h
  | seq a b p q =>
    have k := zero_before s a _ h
    obtain ⟨m,u⟩ := q k
    rw [emit,k] at h
    obtain ⟨n,v⟩ := p h
    exact ⟨n+m,fun f x => by rw [emit,u,v,power_sum]⟩
  | gate i w k =>
    cases e : s i
    · exact ⟨0,fun f x => by rw [emit,e]; rfl⟩
    · rw [emit,e,ite_eq_left rfl] at h
      obtain ⟨n,p⟩ := k h
      exact ⟨n,fun f x => by rw [emit,e,ite_eq_left rfl,p]⟩

/-! The identity probe recovers a genuine iterator in the entire
function-space model, including on arguments that are not shifts. -/

def twoVars (f : Model U) (y : Model o) : Assignment Counts [o,U] :=
  extend (a := o) (D := Counts) y (extend (a := U) (D := Counts) f nil)

theorem free_form {p : Model C} (h : regular C p) :
    (∀ x y, p id x = p id y) ∨
    ∃ w : Trace.Word Empty, ∀ f x, p f x = emit (J := Empty) Empty.elim (symbols f) w x := by
  obtain ⟨t,rfl⟩ := h
  have k : Trace.Good (J := Empty) C
      (fun _ e u => eval dark (twoVars (e 0) (u 0)) t) := by
    refine Trace.fundamental t (fun _ e u => twoVars (e 0) (u 0)) ?_
    intro a i
    cases i with
    | vz => exact Trace.endpoint 0
    | vs j =>
      cases j with
      | vz => exact Trace.letter 0
      | vs j => cases j
  rcases Trace.church k with l|⟨w,_,r⟩
  · exact Or.inl (l Empty.elim (fun _ => Powers.up) (fun _ => some 0))
  · exact Or.inr ⟨w,fun f => congrFun (r Empty.elim (fun _ => Powers.up) (fun _ => some 0) f)⟩

theorem iterator {p : Model C} (h : regular C p)
    (a : p id (some 0) = some 0) (b : p id (some 1) = some 1) :
    ∃ n, p = count n := by
  rcases free_form h with l|⟨w,r⟩
  · cases (a.symm.trans ((l _ _).trans b))
  · obtain ⟨n,f⟩ := free_iterator _ w ((r _ _).symm.trans a)
    exact ⟨n,funext fun g => funext fun x => (r _ _).trans (f g x)⟩

theorem closed_shape {p : Model C} (h : closed C p) :
    (∀ x, p id x = none) ∨ ∃ n, p = count n := by
  obtain ⟨t,rfl⟩ := h
  have k : Ground (J := Empty) (fun _ e u => eval dark nil t (e 0) (u 0)) :=
    ((Trace.closed t).app (Trace.letter 0)).app (Trace.endpoint 0)
  obtain ⟨w,i,_,p⟩ := k
  have z (w : Trace.Word Empty) (x) : emit (J := Empty) Empty.elim (fun _ => id) w x = x := by
    induction w with
    | empty | letter => rfl
    | seq _ _ u v => rw [emit,v,u]
    | gate j => exact Empty.elim j
  have f (x) : eval dark nil t id x = endAt i (Trace.front x (fun _ => none)) :=
    (p Empty.elim (fun _ => id) (Trace.front x (fun _ => none))).trans (z w _)
  rcases i with _|(_|j)
  · exact Or.inl f
  · exact Or.inr (iterator (closed_regular ⟨t,rfl⟩) (f _) (f _))
  · exact Or.inl f

theorem id_count (n : Nat) (x : Base) : count n id x = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem read_count (n : Nat) : count n Powers.up (some 0) = some n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Powers.up ih

/-! Three positive levels. Numerical circuits need only distinguish
one, two and larger answers. The separate level zero is used for
offsets, never for a circuit input. -/
open Powers (offset)

inductive Level
  | one | two | big
  deriving DecidableEq, Repr

def Level.num : Level → Nat
  | .one => 1
  | .two => 2
  | .big => 3

def Level.of (n : Nat) : Level :=
  if n ≤ 1 then .one else if n = 2 then .two else .big

def Level.add (x y : Level) : Level := .of (x.num + y.num)
def Level.mul (x y : Level) : Level := .of (x.num * y.num)

theorem Level.positive (x : Level) : 0 < x.num := by cases x <;> decide
theorem Level.bound (x : Level) : x.num ≤ 3 := by cases x <;> decide
theorem Level.onto (x : Level) : Level.of x.num = x := by cases x <;> rfl

theorem Level.truncate {n : Nat} (h : 0 < n) :
    (Level.of n).num = min n 3 := by
  unfold Level.of
  split
  · change 1 = _; omega
  · split
    · change 2 = _; omega
    · change 3 = _; omega

theorem Level.add_num (x y : Level) : (x.add y).num = min (x.num + y.num) 3 := by
  cases x <;> cases y <;> rfl

theorem Level.mul_num (x y : Level) : (x.mul y).num = min (x.num * y.num) 3 := by
  cases x <;> cases y <;> rfl

def cap : Base → Nat
  | none => 3
  | some n => min n 3

theorem cap_bound (x : Base) : cap x ≤ 3 := by
  cases x with
  | none => exact Nat.le_refl _
  | some n => exact Nat.min_le_right n 3

theorem cap_small {x : Base} {n : Nat} (h : cap x = n) (b : n < 3) : x = some n := by
  cases x <;> simp only [cap] at h
  · omega
  · congr 1; omega

theorem cap_offset (n : Nat) (x : Base) :
    cap (offset n x) = min (n + cap x) 3 := by
  cases x with
  | none => exact (Nat.min_eq_right (show 3 ≤ n + 3 by omega)).symm
  | some i =>
    change min (n+i) 3 = min (n + min i 3) 3
    omega

theorem cap_shift {u v : Base} (h : cap u = cap v) {n m : Nat}
    (k : min n 3 = min m 3) : cap (offset n u) = cap (offset m v) := by
  rw [cap_offset,cap_offset,h]
  omega

theorem min_mul {n m i j : Nat} (h : min n 3 = min m 3) (k : min i 3 = min j 3) :
    min (n*i) 3 = min (m*j) 3 := by
  by_cases l : n = 0
  · simp [l,show m = 0 by omega]
  by_cases r : i = 0
  · simp [r,show j = 0 by omega]
  by_cases a : n = m ∧ i = j
  · rw [a.1,a.2]
  have f := Nat.le_mul_of_pos_right n (show 0 < i by omega)
  have g := Nat.le_mul_of_pos_left i (show 0 < n by omega)
  have b := Nat.le_mul_of_pos_right m (show 0 < j by omega)
  have c := Nat.le_mul_of_pos_left j (show 0 < m by omega)
  omega

theorem cap_iterate (f : Base → Base) (d : Nat)
    (h : ∀ x, cap (f x) = cap (offset d x)) (n : Nat) (x : Base) :
    cap (power f n x) = cap (offset (n*d) x) := by
  induction n with
  | zero => rw [power,Nat.zero_mul,Powers.offset_zero]
  | succ n ih =>
    rw [power,h,Nat.succ_mul,Nat.add_comm (n*d),← Powers.offset_add]
    exact cap_shift ih rfl

/-! A circuit is uniform in all rows. The only row-dependent operations
are the specified unary gates. Each input is a positive integer. -/
abbrev Gates (R : Type) := (R → Level → Level) → Prop
abbrev Formula (R I : Type) := R → (I → Level) → Level

inductive Circuit {R I : Type} (G : Gates R) : Formula R I → Prop where
  | fixed (v : Level) : Circuit G (fun _ _ => v)
  | input (i : I) : Circuit G (fun _ x => x i)
  | add {v w : Formula R I} : Circuit G v → Circuit G w →
      Circuit G (fun r x => (v r x).add (w r x))
  | mul {v w : Formula R I} : Circuit G v → Circuit G w →
      Circuit G (fun r x => (v r x).mul (w r x))
  | apply {f : R → Level → Level} {v : Formula R I} : G f → Circuit G v →
      Circuit G (fun r x => f r (v r x))

variable {R I J : Type} {G : Gates R}

theorem Circuit.plug {v : Formula R I} (h : Circuit G v) (w : I → Formula R J)
    (p : ∀ i, Circuit G (w i)) : Circuit G (fun r x => v r (fun i => w i r x)) := by
  induction h with
  | fixed k => exact .fixed k
  | input i => exact p i
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
  | apply f _ a => exact .apply f a

abbrev Pos := { n : Nat // 0 < n }
abbrev Point (R I : Type) := R × (I → Pos)

def grade (n : Pos) := Level.of n.val
def grades (x : I → Pos) := fun i => grade (x i)
def number (x : Level) : Pos := ⟨x.num,x.positive⟩

theorem grade_num (n : Pos) : (grade n).num = min n.val 3 := Level.truncate n.property
theorem grade_number (x : Level) : grade (number x) = x := x.onto

def Real (G : Gates R) (f : Point R I → Level) :=
  ∃ v : Formula R I, Circuit G v ∧ ∀ z, f z = v z.1 (grades z.2)

def Cost (G : Gates R) (c : Point R I → Nat) :=
  (∀ z, c z = 0) ∨ ∃ f, Real G f ∧ ∀ z, min (c z) 3 = (f z).num

variable {u v : Point R I → Nat}

theorem Real.fixed (x : Level) : Real G (I := I) (fun _ => x) :=
  ⟨_,.fixed x,fun _ => rfl⟩

theorem Cost.fixed (n : Nat) : Cost G (I := I) (fun _ => n) := by
  by_cases h : n = 0
  · exact Or.inl (fun _ => h)
  · exact Or.inr ⟨_,Real.fixed (Level.of n),fun _ => (Level.truncate (n := n) (by omega)).symm⟩

theorem Cost.add (a : Cost G u) (b : Cost G v) : Cost G (fun s => u s + v s) := by
  rcases a with p|⟨x,⟨k,h,e⟩,p⟩
  · simpa only [p,Nat.zero_add] using b
  rcases b with q|⟨y,⟨l,r,f⟩,q⟩
  · simp only [q,Nat.add_zero]
    exact Or.inr ⟨x,⟨k,h,e⟩,p⟩
  right
  refine ⟨fun z => (x z).add (y z),⟨_,.add h r,fun z => by simp only [e,f]⟩,?_⟩
  intro z
  dsimp only
  rw [Level.add_num,← p,← q]
  omega

theorem Cost.mul (a : Cost G u) (b : Cost G v) : Cost G (fun s => u s * v s) := by
  rcases a with p|⟨x,⟨k,h,e⟩,p⟩
  · exact Or.inl (fun s => by simp only [p,Nat.zero_mul])
  rcases b with q|⟨y,⟨l,r,f⟩,q⟩
  · exact Or.inl (fun s => by simp only [q,Nat.mul_zero])
  right
  refine ⟨fun z => (x z).mul (y z),⟨_,.mul h r,fun z => by simp only [e,f]⟩,?_⟩
  intro z
  rw [Level.mul_num]
  exact min_mul ((p z).trans (Nat.min_eq_left (x z).bound).symm)
    ((q z).trans (Nat.min_eq_left (y z).bound).symm)

/-! Shared tests for positive Church arguments. Both proofs use the
same guarded register and the same interpretation of each probe. -/

open Powers (Tape)
variable {d : Nat}

abbrev Family (R I : Type) (a : Ty) := Point R I → Tape → Model a

def Local (a : Ty) (v : Family R I a) := ∀ z t, regular a (v z t)

theorem Level.inj {x y : Level} (h : x.num = y.num) : x = y :=
  x.onto.symm.trans ((congrArg Level.of h).trans y.onto)

def Delivers (v : Family R I C) (f : Formula R I) :=
  ∀ z t, ∃ x : Pos, v z t = count x.val ∧ grade x = f z.1 (grades z.2)

theorem count_bottom (n : Nat) : count n Powers.up none = none := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Powers.up ih

def Clear (v : Family R I C) := ∀ z t, ∃ i, v z t = count i

def Box : Nat → Ty
  | 0 => C
  | k+1 => C ⇒ Box k

abbrev VectorC (d : Nat) := Fin d → Model C

def offer : {d : Nat} → Model (Box d) → VectorC d → Model C
  | 0, h, _ => h
  | _+1, h, x => offer (h (x 0)) (fun i => x i.succ)

def curry : (d : Nat) → (VectorC d → Model C) → Model (Box d)
  | 0, f => f Fin.elim0
  | k+1, f => fun x => curry k (fun v => f (Fin.cases x v))

theorem offer_curry (h : VectorC d → Model C) (x : VectorC d) :
    offer (curry d h) x = h x := by
  induction d with
  | zero =>
    exact congrArg h (funext fun i => i.elim0)
  | succ k ih =>
    apply (ih (fun v => h (Fin.cases (x 0) v)) (fun i => x i.succ)).trans
    exact congrArg h (funext fun i => by cases i using Fin.cases <;> rfl)

def counts (x : I → Pos) : I → Model C := fun i => count (x i).val

def clean (u : Model C) : Model C := fun f x => u id (u f x)
def pass (p u : Model C) : Model C := fun f x => p id (p (fun _ => u f x) x)
def test (p u : Model C) : Model C := fun f x => power (p id) 3 (p (fun _ => u f x) x)

theorem clean_count (n) : clean (count n) = count n :=
  funext fun _ => funext fun _ => id_count n _

theorem pass_pos (i : Pos) (u) : pass (count i.val) u = u := by
  rcases i with ⟨_|n,h⟩
  · cases h
  · exact funext fun _ => funext fun _ => id_count (n+1) _

theorem test_zero (u) : test (count 0) u = count 0 := rfl

theorem test_pos (i : Pos) (u) : test (count i.val) u = u := by
  have a : count i.val id = id := funext (id_count _)
  unfold test
  rw [a]
  rcases i with ⟨_|n,h⟩
  · cases h
  · rfl

def marks : {d : Nat} → VectorC d → Model C → Model C
  | 0, _, u => u
  | _+1, x, u => test (x 0) (marks (fun i => x i.succ) u)

def guardBox (h : Model (Box d)) : Model (Box d) :=
  curry d (fun x => marks x (clean (offer h x)))

theorem marks_pos (x : Fin d → Pos) (u) : marks (counts x) u = u := by
  induction d with
  | zero => rfl
  | succ k ih =>
    apply (test_pos (x 0) (marks (counts fun i => x i.succ) u)).trans
    exact ih _

theorem offer_guard (h : Model (Box d)) (x : Fin d → Pos) :
    offer (guardBox h) (counts x) = clean (offer h (counts x)) := by
  rw [guardBox,offer_curry,marks_pos]

end Matching.Adversary.Probe
