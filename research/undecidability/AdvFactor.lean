import AdvCounter

/-! # What survives a factorization through low-order types?

A ground expression over two positive input sizes either fails or
returns one tape entry plus an offset. We track three facts about
the offset. Its endpoint, whether it is positive, and whether it
grows between the two inputs. None of these records multiplicity. -/

namespace Matching.Adversary.Factor

open Powers (Counts Model Tape offset up black dark count)
open Trim (o U C A)
variable {Γ Δ : Ctx} {a b : Ty}

/-- A positive input grows from Church one to Church two. A zero
offset stays zero. A positive offset may grow. -/
structure Cost where
  val : Bool → Nat
  mono : val false ≤ val true
  zero : val false = 0 → val true = 0

def flat (n : Nat) : Cost := ⟨fun _ => n,Nat.le_refl _,id⟩

def Cost.add (p q : Cost) : Cost :=
  ⟨fun x => p.val x + q.val x,Nat.add_le_add p.mono q.mono,by
    intro h
    exact congr (congrArg Nat.add (p.zero (by omega))) (q.zero (by omega))⟩

def Cost.twice (p : Cost) : Cost :=
  ⟨fun x => if x then p.val x + p.val x else p.val x, Nat.le_trans p.mono (Nat.le_add_right _ _),
    by intro h; simp [p.zero h]⟩

inductive Test where
  | endpoint
  | positive
  | grows

def flag : Test → Cost → Bool
  | .endpoint, _ => false
  | .positive, p => decide (0 < p.val false)
  | .grows, p => decide (p.val false < p.val true)

theorem flag_add (r : Test) (p q : Cost) :
    flag r (p.add q) = (flag r p || flag r q) := by
  have := p.mono
  have := q.mono
  apply Bool.eq_iff_iff.mpr
  cases r <;> simp [flag] <;> simp only [Cost.add] <;> omega

theorem flag_twice (p : Cost) (r : Test) :
    flag r p.twice = flag (match r with | .endpoint => .endpoint | _ => .positive) p := by
  have := p.mono
  have := p.zero
  apply Bool.eq_iff_iff.mpr
  cases r <;> simp [flag,Cost.twice] <;> omega

abbrev Values (a : Ty) := Bool → Tape → Model a
abbrev Base := Bool → Tape → Option Nat

def Silent (v : Base) := ∀ x e, v x e = none
def Returns (v : Base) (j : Nat) (p : Cost) :=
  ∀ x e, v x e = offset (p.val x) (e j)

def Sync (u v : Base) :=
  (Silent u ∧ Silent v) ∨ ∃ j p q,
    Returns u j p ∧ Returns v j q ∧ ∀ r, flag r p = flag r q

theorem Sync.move {u v : Base} (h : Sync u v) {p q : Cost}
    (e : ∀ r, flag r p = flag r q) :
    Sync (fun x t => offset (p.val x) (u x t)) (fun x t => offset (q.val x) (v x t)) := by
  rcases h with ⟨k,l⟩ | ⟨j,s,w,k,l,z⟩
  · exact .inl ⟨fun x t => by dsimp only; rw [k]; rfl,fun x t => by dsimp only; rw [l]; rfl⟩
  · exact .inr ⟨j,p.add s,q.add w,fun x t => by dsimp only; rw [k,Powers.offset_add]; rfl,
      fun x t => by dsimp only; rw [l,Powers.offset_add]; rfl,fun r => by rw [flag_add,flag_add,e,z]⟩

def Linked : (a : Ty) → Values a → Values a → Prop
  | .atom _, u, v => Sync u v
  | .arr a b, f, g => ∀ (ρ : Nat → Nat) (u v : Values a), Linked a u v →
      Linked b (fun x t => f x (t ∘ ρ) (u x t)) (fun x t => g x (t ∘ ρ) (v x t))

theorem Linked.reindex {u v : Values a} (h : Linked a u v) (ρ : Nat → Nat) :
    Linked a (fun x t => u x (t ∘ ρ)) (fun x t => v x (t ∘ ρ)) := by
  cases a with
  | atom =>
    rcases h with ⟨k,l⟩ | ⟨j,p,q,k,l,e⟩
    · exact .inl ⟨fun x t => k x _,fun x t => l x _⟩
    · exact .inr ⟨ρ j,p,q,fun x t => k x _,fun x t => l x _,e⟩
  | arr => exact fun τ => h (τ ∘ ρ)

theorem black_link (a : Ty) : Linked a (fun _ _ => black a) (fun _ _ => black a) := by
  induction a with
  | atom => exact .inl ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | arr _ _ _ ih => exact fun _ _ _ _ => ih

theorem linked_term (t : Tm Γ a) (e d : Bool → Tape → Assignment Counts Γ)
    (h : ∀ {b} (i : Var Γ b), Linked b (fun x u => e x u i) (fun x u => d x u i)) :
    Linked a (fun x u => eval dark (e x u) t) (fun x u => eval dark (d x u) t) := by
  induction t with
  | var i => exact h i
  | con => exact black_link _
  | app _ _ f s => exact f e d h id _ _ (s e d h)
  | lam _ ih =>
    intro ρ u v k
    apply ih (fun x t => extend (u x t) (e x (t ∘ ρ)))
      (fun x t => extend (v x t) (d x (t ∘ ρ)))
    intro _ i
    cases i with
    | vz => exact k
    | vs i => exact (h i).reindex ρ

theorem coordinate (i j : Nat) : Linked (.atom i) (fun _ t => t j) (fun _ t => t j) :=
  .inr ⟨j,flat 0,flat 0,fun _ _ => (Powers.offset_zero _).symm,
    fun _ _ => (Powers.offset_zero _).symm,fun _ => rfl⟩


/-- Applying a related unary pair to a fresh coordinate distinguishes
a translation from a pair of constant functions. -/
theorem unary {u v : Values U} (h : Linked U u v) :
    (∃ f g, Sync f g ∧ (∀ x t z, u x t z = f x t) ∧ (∀ x t z, v x t z = g x t)) ∨
    ∃ p q : Cost, (∀ r, flag r p = flag r q) ∧
      (∀ x t z, u x t z = offset (p.val x) z) ∧
      (∀ x t z, v x t z = offset (q.val x) z) := by
  have a := h Nat.succ _ _ (coordinate 0 0)
  rcases a with ⟨k,l⟩ | ⟨j,p,q,k,l,e⟩
  · exact .inl ⟨fun _ _ => none,fun _ _ => none,.inl ⟨fun _ _ => rfl,fun _ _ => rfl⟩,
      fun x t z => k x (Powers.front z t),fun x t z => l x (Powers.front z t)⟩
  · cases j with
    | zero => exact .inr ⟨p,q,e,fun x t z => k x (Powers.front z t),
        fun x t z => l x (Powers.front z t)⟩
    | succ j =>
      exact .inl ⟨_,_,.inr ⟨j,p,q,fun _ _ => rfl,fun _ _ => rfl,e⟩,
        fun x t z => k x (Powers.front z t),fun x t z => l x (Powers.front z t)⟩

def sample : Bool → Nat := fun x => if x then 2 else 1

theorem parameter : Linked C (fun x _ => count (sample x)) (fun x _ => count (sample x)) := by
  intro _ u v h ρ s t k
  change Sync (fun x l => count (sample x) (u x (l ∘ ρ)) (s x l))
    (fun x l => count (sample x) (v x (l ∘ ρ)) (t x l))
  rcases unary (h.reindex ρ) with ⟨f,g,d,e,a⟩ | ⟨p,q,b,e,a⟩
  · have w {m : Values U} {r : Base} (z : ∀ x l y, m x (l ∘ ρ) y = r x l) (i : Base) :
        (fun x l => count (sample x) (m x (l ∘ ρ)) (i x l)) = r := by
      funext x l
      cases x <;> exact z _ _ _
    erw [w (m := u) e s,w (m := v) a t]
    exact d
  · have w {m : Values U} {r : Cost} (z : ∀ x l y, m x (l ∘ ρ) y = offset (r.val x) y)
        (i : Base) : (fun x l => count (sample x) (m x (l ∘ ρ)) (i x l)) =
          (fun x l => offset (r.twice.val x) (i x l)) := by
      funext x l
      cases x with
      | false => exact z _ _ _
      | true => exact (z _ _ _).trans ((congrArg (offset _) (z _ _ _)).trans
          (Powers.offset_add _ _ _))
    erw [w (m := u) e s,w (m := v) a t]
    exact Sync.move k (fun r => by rw [flag_twice,flag_twice,b])

theorem probe : Linked U (fun _ _ => up) (fun _ _ => up) := by
  intro _ f g h
  have e : up = offset 1 := by
    funext x
    cases x <;> simp [up,offset,Nat.add_comm]
  rw [e]
  exact Sync.move (p := flat 1) (q := flat 1) h (fun _ => rfl)


/-! One Boolean test at a time. The endpoint test can mark any
set of tape coordinates. Failure always returns true. -/

abbrev Paint := Nat → Bool

def more (d : Bool) (u : Paint) : Paint
  | 0 => d
  | i+1 => u i

def Reads (r : Test) (m : Paint) (u : Base) (b : Bool) :=
  (Silent u ∧ b = true) ∨
  ∃ j p, Returns u j p ∧ b = (m j || flag r p)

variable {s t : Base} {r : Test} {m n : Paint} {x y : Bool} {i j : Nat} {p q : Cost}

theorem Returns.live (h : Returns s j p) : ¬ Silent s := by
  intro k
  have v := h true (fun _ => some 0)
  rw [k] at v
  cases v

theorem Returns.det (h : Returns s i p) (k : Returns s j q) : i = j ∧ p = q := by
  have e (x : Bool) (t : Tape) := (h x t).symm.trans (k x t)
  constructor
  · apply Classical.byContradiction
    intro w
    have d := e true (fun l => if l = i then some 0 else none)
    simp [Ne.symm w,offset] at d
  · have a : p.val = q.val := by
      funext z
      have d := e z (fun _ => some 0)
      simpa [offset] using d
    cases p
    cases q
    cases a
    rfl

theorem Returns.read (h : Returns s i p) (k : Reads r m s x) : x = (m i || flag r p) := by
  rcases k with ⟨a,_⟩ | ⟨j,q,a,h'⟩
  · exact (h.live a).elim
  · obtain ⟨rfl,rfl⟩ := h.det a
    exact h'

theorem sync_iff : Sync s t ↔ ∀ u m, ∃ x, Reads u m s x ∧ Reads u m t x := by
  constructor
  · rintro (⟨a,b⟩ | ⟨j,p,q,a,b,e⟩) u m
    · exact ⟨true,.inl ⟨a,rfl⟩,.inl ⟨b,rfl⟩⟩
    · exact ⟨_,.inr ⟨j,p,a,rfl⟩,.inr ⟨j,q,b,by rw [e]⟩⟩
  · intro h
    obtain ⟨_,a,b⟩ := h .endpoint (fun _ => false)
    rcases a with ⟨k,rfl⟩ | ⟨i,p,k,rfl⟩ <;> rcases b with ⟨l,w⟩ | ⟨j,q,l,w⟩
    · exact .inl ⟨k,l⟩
    · cases w
    · cases w
    · have ij : i = j := by
        obtain ⟨_,c,d⟩ := h .endpoint (fun v => decide (v = i))
        have e := (k.read c).symm.trans (l.read d)
        exact Eq.symm (by simpa [flag] using e)
      subst j
      refine .inr ⟨i,p,q,k,l,?_⟩
      intro u
      obtain ⟨_,c,d⟩ := h u (fun _ => false)
      simpa using (k.read c).symm.trans (l.read d)

theorem Reads.mono (h : Reads r m s x) (k : Reads r n s y)
    (e : ∀ j, m j = true → n j = true) : x = true → y = true := by
  rcases h with ⟨a,_⟩ | ⟨j,p,a,rfl⟩
  · rcases k with ⟨_,w⟩ | ⟨_,_,l,_⟩
    · exact fun _ => w
    · exact (l.live a).elim
  · rw [a.read k]
    simp only [Bool.or_eq_true]
    exact Or.imp (e j) id

theorem Reads.raise (h : Reads r m s x) (b : Bool) :
    Reads r (more b m) (fun z e => s z (e ∘ Nat.succ)) x := by
  rcases h with ⟨k,w⟩ | ⟨j,p,k,w⟩
  · exact .inl ⟨fun z e => k z _,w⟩
  · exact .inr ⟨j+1,p,fun z e => k z _,w⟩

theorem Reads.plug (h : Reads r (more x m) s y) (k : Reads r m t x) :
    Reads r m (fun z e => s z (Powers.front (t z e) e)) y := by
  rcases h with ⟨a,w⟩ | ⟨i,p,a,w⟩
  · exact .inl ⟨fun z e => a z _,w⟩
  · cases i with
    | succ i => exact .inr ⟨i,p,fun z e => a z _,w⟩
    | zero =>
      change y = (x || flag r p) at w
      have b (z e) : s z (Powers.front (t z e) e) = offset (p.val z) (t z e) := a z _
      rcases k with ⟨l,rfl⟩ | ⟨j,q,l,rfl⟩
      · exact .inl ⟨fun z e => by dsimp only; rw [b,l]; rfl,by simpa using w⟩
      · refine .inr ⟨j,p.add q,?_,?_⟩
        · intro z e
          dsimp only
          rw [b,l,Powers.offset_add]
          rfl
        · rw [w,flag_add,Bool.or_assoc,Bool.or_comm (flag r q)]

end Matching.Adversary.Factor

/-! # A two-element test for low-order representations

Every observation of an argument of order at most two is represented
by a monotone Boolean function. An argument of a type of order three
has order at most two, so agreement in the Boolean model suffices for
a common choice of endpoint and for agreement on growth. -/

namespace Matching.Adversary.Factor

open Powers (Counts Model Tape dark black nil)
variable {Γ : Ctx} {a b : Ty} {i : Nat} {r : Test} {m n : Paint}

abbrev Bits (_ : Nat) := Bool
abbrev Bit := Val Bits

def Below : (a : Ty) → Bit a → Bit a → Prop
  | .atom _, x, y => x = true → y = true
  | .arr a b, f, g => ∀ x y, Below a x x → Below a y y → Below a x y → Below b (f x) (g y)

def top : (a : Ty) → Bit a
  | .atom _ => true
  | .arr _ b => fun _ => top b

def white : Constants Bits := fun a _ => top a
def blank : Assignment Bits [] := fun x => nomatch x

theorem top_below (a : Ty) : Below a (top a) (top a) := by
  induction a with
  | atom => exact id
  | arr _ _ _ ih => exact fun _ _ _ _ _ => ih

def Rel (e g : Assignment Bits Γ) := ∀ {b} (i : Var Γ b), Below b (e i) (g i)

theorem below_term (t : Tm Γ a) (e g : Assignment Bits Γ)
    (p : Rel e e) (q : Rel g g) (k : Rel e g) :
    Below a (eval white e t) (eval white g t) := by
  induction t with
  | var x => exact k x
  | con => exact top_below _
  | app _ _ l h =>
    exact l e g p q k _ _ (h e e p p p) (h g g q q q) (h e g p q k)
  | lam _ ih =>
    intro x y hx hy hxy
    apply ih (extend x e) (extend y g)
    · intro _ j
      cases j with
      | vz => exact hx
      | vs j => exact p j
    · intro _ j
      cases j with
      | vz => exact hy
      | vs j => exact q j
    · intro _ j
      cases j with
      | vz => exact hxy
      | vs j => exact k j

def Shows (r : Test) (m : Paint) : (a : Ty) → Values a → Bit a → Prop
  | .atom _, v, b => Reads r m v b
  | .arr a b, f, k => ∀ u x, Shows r m a u x →
      Shows r m b (fun z e => f z e (u z e)) (k x)

theorem top_shows (a : Ty) : Shows r m a (fun _ _ => black a) (top a) := by
  induction a with
  | atom => exact .inl ⟨fun _ _ => rfl,rfl⟩
  | arr _ _ _ ih => exact fun _ _ _ => ih

theorem shows_term (t : Tm Γ a) (e : Bool → Tape → Assignment Counts Γ) (g : Assignment Bits Γ)
    (h : ∀ {b} (i : Var Γ b), Shows r m b (fun x u => e x u i) (g i)) :
    Shows r m a (fun x u => eval dark (e x u) t) (eval white g t) := by
  induction t with
  | var i => exact h i
  | con => exact top_shows _
  | app _ _ l k => exact l e g h _ _ (k e g h)
  | lam _ ih =>
    intro u x k
    apply ih (fun z s => extend (u z s) (e z s)) (extend x g)
    intro _ i
    cases i with
    | vz => exact k
    | vs j => exact h j

theorem first_order (h : (a ⇒ b).order ≤ 2) : (∃ i, a = .atom i) ∧ b.order ≤ 2 := by
  have k := Nat.max_le.mp h
  have l : ∀ t : Ty, 1 ≤ t.order := by
    intro t
    cases t with
    | atom => exact Nat.le_refl _
    | arr => exact Nat.le_trans (Nat.succ_pos _) (Nat.le_max_left _ _)
  refine ⟨?_,k.2⟩
  cases a with
  | atom i => exact ⟨i,rfl⟩
  | arr x y =>
    have u : x.order + 1 ≤ (x ⇒ y).order := Nat.le_max_left _ _
    have := l x
    omega

variable {s t : Values a} {f g : Bit a} {d : Bool}

theorem Shows.plug (h : Shows r (more d m) a s f) (k : a.order ≤ 2)
    {v : Base} (p : Reads r m v d) :
    Shows r m a (fun x e => s x (Powers.front (v x e) e)) f := by
  induction a with
  | atom => exact Reads.plug h p
  | arr a b _ ih =>
    obtain ⟨⟨i,rfl⟩,u⟩ := first_order k
    intro y z l
    exact ih (h (fun x e => y x (e ∘ Nat.succ)) z (Reads.raise l d)) u

def Uniform (r : Test) (m : Paint) (a : Ty) (s : Values a) (f : Bit a) :=
  ∀ (ρ : Nat → Nat) (n : Paint), (∀ j, n (ρ j) = m j) →
    Shows r n a (fun z t => s z (t ∘ ρ)) f

theorem Uniform.here (h : Uniform r m a s f) : Shows r m a s f :=
  h id _ (fun _ => rfl)

theorem ground_uniform {s' : Base} (h : Reads r m s' d) :
    Uniform r m (.atom i) s' d := by
  intro ρ n e
  rcases h with ⟨v,w⟩|⟨j,p,v,w⟩
  · exact .inl ⟨fun x t => v x _,w⟩
  · exact .inr ⟨ρ j,p,fun x t => v x _,by rw [e,w]⟩

theorem at_fresh {u : Values (.atom i ⇒ b)} {v : Bit (.atom i ⇒ b)}
    (h : Uniform r m (.atom i ⇒ b) u v) (x : Bool) :
    Uniform r (more x m) b (fun z t => u z (t ∘ Nat.succ) (t 0)) (v x) := by
  intro ρ n p
  have q := h (ρ ∘ Nat.succ) n (fun j => p (j+1))
  exact q (fun _ t => t (ρ 0)) x (.inr ⟨ρ 0,flat 0,fun _ _ => (Powers.offset_zero _).symm,
    by rw [p]; cases r <;> cases x <;> rfl⟩)

theorem Uniform.mono (h : Uniform r m a s f) (l : Uniform r n a s g) (k : a.order ≤ 2)
    (e : ∀ j, m j = true → n j = true) : Below a f g := by
  induction a generalizing m n with
  | atom => exact Reads.mono h.here l.here e
  | arr a b _ ih =>
    obtain ⟨⟨i,rfl⟩,u⟩ := first_order k
    intro x y _ _ w
    exact ih (at_fresh h x) (at_fresh l y) u (fun j => by
      cases j with
      | zero => exact w
      | succ i => exact e i)

def lift (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i + 1

theorem abstract_fresh {u : Values (.atom i ⇒ b)} {v : Bit (.atom i ⇒ b)}
    (k : b.order ≤ 2)
    (h : ∀ x : Bool, Uniform r (more x m) b (fun z t => u z (t ∘ Nat.succ) (t 0)) (v x)) :
    Uniform r m (.atom i ⇒ b) u v := by
  intro ρ n e y x l
  have w := h x (lift ρ) (more x n) (fun j => by
    cases j with
    | zero => rfl
    | succ i => exact e i)
  exact Shows.plug w k l

/-- A common monotone Boolean response at *every* first-order arity. -/
theorem low (h : Linked a s t) (k : a.order ≤ 2) (r : Test) (m : Paint) :
    ∃ x, Uniform r m a s x ∧ Uniform r m a t x := by
  induction a generalizing m with
  | atom =>
    obtain ⟨x,p,q⟩ := sync_iff.mp h r m
    exact ⟨x,ground_uniform p,ground_uniform q⟩
  | arr a b _ ih =>
    obtain ⟨⟨i,rfl⟩,u⟩ := first_order k
    have w (x : Bool) := ih (h Nat.succ _ _ (coordinate i 0)) u (more x m)
    exact ⟨fun x => Classical.choose (w x),
      abstract_fresh u (fun x => (Classical.choose_spec (w x)).1),
      abstract_fresh u (fun x => (Classical.choose_spec (w x)).2)⟩


def Bridge (a : Ty) (s t : Values a) :=
  ∀ (ρ : Nat → Nat) (r : Test) (m : Paint), ∃ f g,
    Below a f g ∧ Below a g f ∧
    Shows r m a (fun z e => s z (e ∘ ρ)) f ∧ Shows r m a (fun z e => t z (e ∘ ρ)) g

theorem high (h : Bridge a s t) (k : a.order ≤ 3) : Linked a s t := by
  induction a with
  | atom =>
    apply sync_iff.mpr
    intro r m
    obtain ⟨x,y,p,q,u,v⟩ := h id r m
    have e : x = y := Bool.eq_iff_iff.mpr ⟨p,q⟩
    subst y
    exact ⟨x,u,v⟩
  | arr a b _ ih =>
    obtain ⟨d,e⟩ := Nat.max_le.mp k
    intro ρ u v p
    refine ih ?_ e
    intro τ r m
    obtain ⟨f,g,x,y,l,w⟩ := h (τ ∘ ρ) r m
    obtain ⟨z,m1,m2⟩ := low (p.reindex τ) (Nat.le_of_succ_le_succ d) r m
    have a' := m1.mono m1 (Nat.le_of_succ_le_succ d) (fun _ => id)
    exact ⟨f z,g z,x _ _ a' a' a',y _ _ a' a' a',l _ z m1.here,w _ z m2.here⟩

def Same (u v : Tm [] a) :=
  Below a (eval white blank u) (eval white blank v) ∧
  Below a (eval white blank v) (eval white blank u)

/-- Auxiliary types and internal redexes have no order limit. -/
theorem low_code {u v : Tm [] a} (h : Same u v) (k : a.order ≤ 3) :
    Linked a (fun _ _ => eval dark nil u) (fun _ _ => eval dark nil v) := by
  apply high _ k
  intro ρ r m
  exact ⟨_,_,h.1,h.2,shows_term u (fun _ _ => nil) blank (fun i => nomatch i),
    shows_term v (fun _ _ => nil) blank (fun i => nomatch i)⟩


open Trim (o C)
open Powers (observe numeral)

def trials (s : Sub Γ []) (t : Tm (C :: Γ) C) (x : Bool) :=
  observe (sub (push (numeral (sample x)) s) t)

def start : Tape := fun _ => some 0

theorem change_test {u v : Base} (h : Sync u v) :
    u false start = u true start ↔ v false start = v true start := by
  rcases h with ⟨p,q⟩ | ⟨j,p,q,k,l,w⟩
  · rw [p,p,q,q]
  · have e := w .grows
    have d : (p.val false < p.val true) ↔ (q.val false < q.val true) := by
      simpa [flag] using Bool.eq_iff_iff.mp e
    have := p.mono
    have := q.mono
    rw [k,k,l,l]
    simp only [Powers.offset,start,Option.map_some,Nat.add_zero,Option.some.injEq]
    omega

def useAt (s : Sub Γ []) (x : Bool) : Assignment Counts (C :: Γ) :=
  fun i => eval dark nil (push (numeral (sample x)) s i)

theorem trials_eq (s : Sub Γ []) (t : Tm (C :: Γ) C) (x : Bool) :
    trials s t x = eval dark (useAt s x) t Powers.up (some 0) := by
  rw [trials,observe,eval_sub]
  rfl

/-- A finite tuple of low-order inputs may change the answer.
It cannot change whether the answer depends on a positive argument. -/
theorem sensitivity (σ τ : Sub Γ []) (d : ∀ {b}, Var Γ b → b.order ≤ 3)
    (h : ∀ {b} (i : Var Γ b), Same (σ i) (τ i)) (t : Tm (C :: Γ) C) :
    trials σ t false = trials σ t true ↔ trials τ t false = trials τ t true := by
  have v : ∀ {b} (i : Var (C :: Γ) b), Linked b
      (fun x _ => useAt σ x i) (fun x _ => useAt τ x i) := by
    intro b i
    cases i with
    | vz =>
      have n (σ : Sub Γ []) : (fun x (_ : Tape) => useAt σ x .vz) =
          (fun x _ => Powers.count (sample x)) := by
        funext x e f z
        exact Powers.eval_numeral dark nil _ _ _
      rw [n,n]
      exact parameter
    | vs i => exact low_code (h i) (d i)
  have k := linked_term t (fun x _ => useAt σ x) (fun x _ => useAt τ x) v
  simp only [trials_eq]
  exact change_test (k id _ _ probe id _ _ (coordinate 0 0))

/-- An arbitrary family of encoders sharing a single high-order input. -/
def encode (u : Tm [] a) (e : Sub Γ [a]) : Sub Γ [] :=
  fun i => sub (push u empty) (e i)

theorem Same.encode_pair {u v : Tm [] a} (h : Same u v) (e : Sub Γ [a])
    (i : Var Γ b) : Same (encode u e i) (encode v e i) := by
  have refl (u : Tm [] a) : Below a (eval white blank u) (eval white blank u) :=
    below_term u blank blank (fun j => nomatch j) (fun j => nomatch j) (fun j => nomatch j)
  have step (u v : Tm [] a) (p : Below a (eval white blank u) (eval white blank v)) :
      Rel (fun j => eval white blank (push u empty j)) (fun j => eval white blank (push v empty j)) := by
    intro c j
    cases j with
    | vz => exact p
    | vs j => cases j
  simp only [Same,encode,eval_sub]
  exact ⟨below_term _ _ _ (step u u (refl u)) (step v v (refl v)) (step _ _ h.1),
    below_term _ _ _ (step v v (refl v)) (step u u (refl u)) (step _ _ h.2)⟩

theorem Same.factor {u v : Tm [] a} (h : Same u v) (e : Sub Γ [a])
    (d : ∀ {b}, Var Γ b → b.order ≤ 3) (t : Tm (C :: Γ) C) :
    trials (encode u e) t false = trials (encode u e) t true ↔
      trials (encode v e) t false = trials (encode v e) t true :=
  sensitivity _ _ d (h.encode_pair e) t


open Trim (U)

/-- A monotone endomap of the two-element chain is idempotent. -/
theorem unary_shape {f : Bit U} (h : Below U f f) :
    f = id ∨ ∃ b : Bool, f = fun _ => b := by
  cases p : f false <;> cases q : f true
  · exact .inr ⟨false,by funext x; cases x <;> assumption⟩
  · exact .inl (by funext x; cases x <;> assumption)
  · have k := h false true id id (fun z => nomatch z) p
    exact nomatch k.symm.trans q
  · exact .inr ⟨true,by funext x; cases x <;> assumption⟩

theorem positive_eval {f : Bit U} (p : Below U f f) (n : Nat) :
    eval white blank (numeral (n+1)) f = f := by
  funext x
  erw [Powers.eval_numeral white blank _ _ _]
  rcases unary_shape p with rfl | ⟨b,rfl⟩
  · induction n with
    | zero => rfl
    | succ n h => exact h
  · rfl

theorem positive_same (n m : Nat) :
    Same (numeral (n+1)) (numeral (m+1)) := by
  have h (i j : Nat) : Below C (eval white blank (numeral (i+1)))
      (eval white blank (numeral (j+1))) := by
    intro f g p q r
    rw [positive_eval p,positive_eval q]
    exact r
  exact ⟨h n m,h m n⟩

/-- The tuples need not come from a common encoding algorithm. -/
inductive Positive : {b : Ty} → Tm [] b → Prop where
  | num (n : Nat) : Positive (numeral (n+1))

theorem positive_tuple (σ τ : Sub Γ []) (p : ∀ {b} (i : Var Γ b), Positive (σ i))
    (q : ∀ {b} (i : Var Γ b), Positive (τ i)) (t : Tm (C :: Γ) C) :
    trials σ t false = trials σ t true ↔ trials τ t false = trials τ t true := by
  apply sensitivity
  · intro b i
    have low {b : Ty} {u : Tm [] b} (v : Positive u) : b.order ≤ 3 := by
      cases v
      exact Nat.le_refl _
    exact low (p i)
  · intro b i
    have pair {b : Ty} {u v : Tm [] b} (j : Positive u) (k : Positive v) : Same u v := by
      cases j
      cases k
      exact positive_same _ _
    exact pair (p i) (q i)


/-- Allowing zero lets a Church code discard the varying argument. -/
def switch : Tm [C,C] C :=
  .lam (.lam (.app (.app (.var (.vs (.vs (.vs .vz))))
    (.lam (.app (.app (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz))))
      (.var (.vs .vz))))) (.app (.var (.vs .vz)) (.var .vz))))

theorem zero_one (x : Bool) :
    trials (push (numeral 0) empty) switch x = some 1 ∧
    trials (push (numeral 1) empty) switch x = some (sample x) := by
  cases x <;> exact ⟨rfl,rfl⟩

end Matching.Adversary.Factor
