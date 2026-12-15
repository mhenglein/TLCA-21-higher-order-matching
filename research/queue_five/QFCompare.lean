import QFSource

/-! # Evaluation relations and one-field interpretations -/

namespace Matching.Adversary.Five

variable {M E A A' F T Z : Type}

def Unary (R : A → A' → Prop) (h : U A) (k : U A') :=
  ∀ ⦃x y⦄, R x y → R (h x) (k y)

def Binary (R : A → A' → Prop) (h : B A) (k : B A') :=
  ∀ ⦃x y x' y'⦄, R x x' → R y y' → R (h x y) (k x' y')

def Fields (R : A → A' → Prop) (u : Frame A) (u' : Frame A') := ∀ i, Unary R (u i) (u' i)
def Tagged (R : A → A' → Prop) (v : Tags A) (v' : Tags A') := ∀ i, Binary R (v i) (v' i)

def Child (R : A → A' → Prop)
    (h : Frame A → Tags A → A) (h' : Frame A' → Tags A' → A') :=
  ∀ ⦃u u' v v'⦄, Fields R u u' → Tagged R v v' → R (h u v) (h' u' v')

structure Respect (R : A → A' → Prop) (a : Ops M E A) (b : Ops M E A') : Prop where
  fail : R a.bad b.bad
  stop : ∀ e ⦃u u' v v'⦄, Fields R u u' → Binary R v v' → R (a.stop e u v) (b.stop e u' v')
  move : ∀ m ⦃u u' v v' k k'⦄, Fields R u u' → Tagged R v v' → Child R k k' →
    R (a.move m u v k) (b.move m u' v' k')

theorem transfer {R : A → A' → Prop} {a : Ops M E A} {b : Ops M E A'}
    (h : Respect R a b) (t : Node M E F T Z)
    {p : F → Frame A} {p' : F → Frame A'}
    {q : T → B A} {q' : T → B A'} {z : Z → A} {z' : Z → A'}
    (hp : ∀ f, Fields R (p f) (p' f)) (hq : ∀ r, Binary R (q r) (q' r))
    (hz : ∀ x, R (z x) (z' x)) : R (run a p q z t) (run b p' q' z' t) := by
  induction t with
  | dead => exact h.fail
  | point x => exact hz x
  | field i f t ih => exact hp f i (ih hp hq hz)
  | tag r l s ih jh => exact hq r (ih hp hq hz) (jh hp hq hz)
  | stop e u v ih jh =>
    rw [run, run]
    apply h.stop
    · intro i x y xy
      exact ih i hp hq (fun | none => xy | some r => hz r)
    · intro x y x' y' xx yy
      exact jh hp hq (fun | .inl false => xx | .inl true => yy | .inr r => hz r)
  | move m u v k ih jh kh =>
    rw [run, run]
    apply h.move
    · intro i x y xy
      exact ih i hp hq (fun | none => xy | some r => hz r)
    · intro i x y x' y' xx yy
      exact jh i hp hq (fun | .inl false => xx | .inl true => yy | .inr r => hz r)
    · intro r s l l' rs ll'
      exact kh (fun | none => rs | some r => hp r)
        (fun | .inl i => ll' i | .inr t => hq t) hz

theorem fields_set {R : A → A' → Prop} {x : A} {y : A'} (d : R x y)
    {i : Slot} {p : U A} {q : U A'} (pq : Unary R p q) :
    Fields R (set x i p) (set y i q) := by
  intro j
  by_cases h : j = i
  · subst j
    simpa [set] using pq
  · simp only [set, ite_eq_right h]
    exact fun _ _ _ => d

theorem tagged_black {R : A → A' → Prop} {x : A} {y : A'} (d : R x y) :
    Tagged R (black x) (black y) := fun _ _ _ _ _ _ _ => d

def charge (M E : Type) (i : Slot) : Ops M E Nat where
  bad := 3
  stop := fun _ u _ => u i 0 + 1
  move := fun _ u _ k => k (set 3 i (u i)) (black 3)

def count (M E : Type) (i : Slot) : Ops M E Nat where
  bad := 3
  stop := fun _ u _ => u i 0
  move := fun _ u _ k => k (set 3 i (u i)) (black 3)

def first (M E : Type) (i : Slot) : Ops M E Nat where
  bad := 3
  stop := fun _ u _ => u i 3
  move := fun _ u _ k => k (set 3 i (constU (u i 3))) (black 3)

def copyOp (M E : Type) (i : Slot) (d : A) : Ops M E A where
  bad := d
  stop := fun _ _ _ => d
  move := fun _ u _ k =>
    k (set d i (constU (k (set d i (u i)) (black d)))) (black d)

def copy (M E : Type) (i : Slot) : Ops M E Nat :=
  { copyOp M E i 3 with stop := fun _ u _ => u i 0 }

def pair (M E : Type) (j i : Slot) : Ops M E Nat where
  bad := 3
  stop := fun _ u _ => u j (u i 1)
  move := fun _ u _ k =>
    k (set 3 j (constU (k (fun l => if l = j then u j else set 3 i (u i) l) (black 3))))
      (black 3)

def see (o : Ops M E Nat) (i : Slot) (p : F → U Nat) (t : Body M E F T) :=
  run o (place 3 i p) (black 3) void t

def trial (o : Ops M E Nat) (i : Slot) (p : F → U Nat) (t : Field M E F T) :=
  atField o (place 3 i p) (black 3) t

theorem charge_move (i : Slot) (p : F → U Nat) (m : M) (u v)
    (k : Body M E (Option F) (Bool ⊕ T)) :
    see (charge M E i) i p (.move m u v k) =
      see (charge M E i) i (push (trial (charge M E i) i p (u i)) p) k := by
  simp only [see, run, charge, push_set, black_extend]
  rfl

theorem first_move (i : Slot) (p : F → U Nat) (m : M) (u v)
    (k : Body M E (Option F) (Bool ⊕ T)) :
    see (first M E i) i p (.move m u v k) =
      see (first M E i) i (push (constU (trial (first M E i) i p (u i) 3)) p) k := by
  simp only [see, run, first, push_set, black_extend]
  rfl

theorem copy_move (i : Slot) (p : F → U Nat) (m : M) (u v)
    (k : Body M E (Option F) (Bool ⊕ T)) :
    see (copy M E i) i p (.move m u v k) =
      see (copy M E i) i
        (push (constU (see (copy M E i) i (push (trial (copy M E i) i p (u i)) p) k)) p) k := by
  simp only [see, run, copy, copyOp, push_set, black_extend]
  rfl

end Matching.Adversary.Five
