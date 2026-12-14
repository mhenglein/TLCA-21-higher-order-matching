import AdvGate

/-! # Forcing one register choice across all tests -/

/-! A singleton and its complement are the two probes used for
colour c. Composing them detects two incompatible active colours. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {q : Demand D n} {f g : Wires D n}

variable [DecidableEq D] {v : Formula (Row D n) D}

def only (c i : D) : Wire := if i = c then id else off
def rest (c i : D) : Wire := if i = c then off else id

def first (c : D) (a : Port D) := feed a (only c)
def other (c : D) (a : Port D) := feed a (rest c)
def paired (c : D) (a : Port D) := first c a (other c a two)

theorem gate_first (p : Circuit (Gate B) v) (c : D) :
    Gate B (fun r => first c (v r)) := by
  apply combine p (fun i _ => only c i)
  intro i
  unfold only
  split
  · exact gate_id _
  · exact gate_fixed _ _

theorem gate_other (p : Circuit (Gate B) v) (c : D) :
    Gate B (fun r => other c (v r)) := by
  apply combine p (fun i _ => rest c i)
  intro i
  unfold rest
  split
  · exact gate_fixed _ _
  · exact gate_id _

theorem Eligible.first {a : Port D} {c : D} (h : Eligible a c) : Live (first c a) := by
  constructor
  · have k : (fun i => only c i one) = fun _ => one := by
      funext i
      unfold only
      split <;> rfl
    unfold Paths.first feed
    rw [k]
    exact h.1
  · exact h.2 _ (by simp [only])

theorem Eligible.other {a : Port D} {c i : D} (h : Eligible a i) (k : i ≠ c) :
    Live (other c a) := by
  constructor
  · have l : (fun i => rest c i one) = fun _ => one := by
      funext j
      unfold rest
      split <;> rfl
    unfold Paths.other feed
    rw [l]
    exact h.1
  · exact h.2 _ (by simp [rest,k])

structure Tests (v : Formula (Row D n) D) : Prop where
  mixed : ∀ u, Fix (diag (v (mix u)))
  sameAt : ∀ c, other c (v (same c)) two = one
  groupAt : ∀ c u, paired c (v (group c u)) = one

theorem forced_same (p : Circuit (Gate B) v) (h : Tests v) (c i : D)
    (a : Eligible (v (mix (constant c))) i) : i = c :=
  Classical.byContradiction fun k => (gate_other p c).transmit (.same c) (a.other k) (h.sameAt c)

theorem forced_group (p : Circuit (Gate B) v) (h : Tests v)
    {m l : Mode D} (s : Single m) (t : Single l) (u w : Env D n) (c i : D)
    (a : Eligible (v ⟨m,u⟩) c) (b : Eligible (v ⟨l,w⟩) i)
    (e : ∀ j, u j = c ↔ w j = c) : i = c := by
  apply Classical.byContradiction
  intro k
  have x := (gate_first p c).transmit (.group s c u w e) a.first
  have y := (gate_other p c).transmit (.group t c w w (fun _ => Iff.rfl)) (b.other k)
  exact ((gate_first p c).shape (group c w)).opens x y (h.groupAt c w)

theorem choose_slot (t : Triple D) (p : Circuit (Gate B) v) (h : Tests v) :
    ∃ j : Name n, ∀ m, Single m → ∀ (u : Env D n) i, Eligible (v ⟨m,u⟩) i → i = u j := by
  have g (u) : ∃ i, Eligible (v (mix u)) i := by
    obtain ⟨i,a,_⟩ := trace_fix p (r := mix u) (w := fun _ => id) (h.mixed u)
    exact ⟨i,a⟩
  let k (u) := Classical.choose (g u)
  have a (u) : Eligible (v (mix u)) (k u) := Classical.choose_spec (g u)
  have l : Rule k := by
    constructor
    · exact fun c => forced_same p h c _ (a _)
    · intro u w c e r
      subst c
      exact forced_group p h .mix .mix u w _ _ (a u) (a w) r
  obtain ⟨j,z⟩ := l.position t
  refine ⟨j,fun _ s u i b => ?_⟩
  exact (forced_group p h .mix s u u _ i (a u) b (fun _ => Iff.rfl)).trans (z u)

end Matching.Adversary.Arena.Paths

/-! Register masks can vary by row. No mask can itself satisfy
the final tests, since it shuts off at LOW. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {q : Demand D n} {f g : Wires D n}

variable [DecidableEq D]

def bit : Mode D → D → D → Bool
  | .high, _, _ | .kill, _, _ => true
  | .low, _, _ => false
  | .mix, i, j | .game _, i, j => decide (j = i)
  | .same c, _, j => decide (j = c)
  | .group c, i, j => decide ((i = c) ↔ (j = c))

def pick (b : Bool) : Wire := if b then id else off

def mask (i : Name n) (c : D) : Wires D n :=
  fun w => pick (bit w.mode (w.slots i) c)

theorem pick_shape (b) : Shape (pick b) := by
  cases b
  · exact .blank
  · exact .direct

theorem pick_live {b} : Live (pick b) → b = true := by
  cases b with
  | false => exact fun h => (h.2 rfl).elim
  | true => exact fun _ => rfl

theorem pick_open {b} (h : b = true) : Open (pick b) := by
  subst b
  exact id_fix.live.2

theorem single_bit {m : Mode D} (p : Single m) (i j : D) :
    bit m i j = true ↔ j = i := by
  cases p <;> simp [bit]

theorem gate_mask (B : Board D) (i : Name n) (c : D) : Gate B (mask i c) := by
  constructor
  · exact fun _ => pick_shape _
  · intro r t k p
    apply pick_open
    have b := pick_live p
    cases k with
    | low | high => rfl
    | negative => cases b
    | @group m s j u v a =>
      have e : c = u i := (single_bit s _ _).mp b
      change bit (.group j) (v i) c = true
      rw [bit,decide_eq_true_eq,e]
      exact (a _).symm
    | same j =>
      have e : c = j := (single_bit .mix _ _).mp b
      change bit (.same j) _ c = true
      simp [bit,e]
  · intro q p
    exact (fixed_never one (p.yes .low)).elim

structure Palette (D : Type) where
  all : List D
  full : ∀ i, i ∈ all
  triple : Triple D

def Palette.pairs (P : Palette D) := P.all.flatMap fun i => P.all.map fun j => (i,j)

omit [DecidableEq D] in
theorem Palette.covers (P : Palette D) (p : D × D) : p ∈ P.pairs := by
  rcases p with ⟨a,b⟩
  exact List.mem_flatMap.mpr ⟨a,P.full a,List.mem_map.mpr ⟨b,P.full b,rfl⟩⟩

def canonical (m : Nat) : Palette (Fin (m+3)) where
  all := List.finRange _
  full i := List.mem_finRange i
  triple := subsetTriple m

end Matching.Adversary.Arena.Paths

/-! Stop is the only operation whose KILL row is always shut.
Its two negative tests force the register used at the game rows. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
abbrev Ports (D : Type) (n : Nat) := Formula (Row D n) D

variable {B : Board D} {q : Demand D n} {s t : Ports D n} {u : Wires D (n+2)}

def finalTable (g : Game D) (s : Port D) : Wire := feed s (fun i => pick (g.accept i))

def check (b : Level) : Wire := times id (fun _ => b)

theorem check_shape (b) : Shape (check b) := Shape.direct.times (shape_fixed _)
theorem check_open (b) : Open (check b) := fun h => id_fix.live.2 ((mul_cold _ _).mp h).1
theorem checked {b} (p : check b one = one) : b = one := ((mul_cold _ _).mp p).2

def stopAt [DecidableEq D] (B : Board D) : Mode D → Port D → Wire
  | .high, _ | .low, _ => id
  | .kill, _ => off
  | .mix, a => diag a
  | .same c, a => check (other c a two)
  | .group c, a => check (paired c a)
  | .game b, a => finalTable (B.game b) a

def stop [DecidableEq D] (B : Board D) (s : Ports D n) : Wires D n :=
  fun w => stopAt B w.mode (s w)

def Selected (s : Ports D n) (j : Name n) :=
  ∀ m, Single m → ∀ (v : Env D n) i, Eligible (s ⟨m,v⟩) i → i = v j

theorem reached (p : Circuit (Gate B) s) {b : Bool} {v : Env D n}
    {w : D → Wire} {j} (a : Selected s j) (h : Fix (feed (s (game b v)) w)) :
    Fix (w (v j)) := by
  obtain ⟨i,k,l⟩ := trace_fix p h
  exact (a _ (.game b) v i k) ▸ l

theorem accept_fix {b : Bool} (a : Fix (pick b)) : b = true := pick_live a.live

variable [DecidableEq D]

theorem stop_shape (p : Circuit (Gate B) s) (r : Row D n) : Shape (stop B s r) := by
  rcases r with ⟨m,v⟩
  cases m with
  | high | low => exact .direct
  | kill => exact .blank
  | mix => exact (diag_gate p).shape _
  | same | group => exact check_shape _
  | game => exact shape_feed p _ (fun _ => pick_shape _)

theorem stop_negative {r} (a : Neg r) : Open (stop B s r) := by
  cases a <;> exact check_open _

theorem stop_gate (T : Triple D) (p : Circuit (Gate B) s) : Gate B (stop B s) := by
  refine ⟨stop_shape p,?_,?_⟩
  · intro r w k _
    cases k with
    | low | high => exact id_fix.live.2
    | negative a => exact stop_negative a
    | same | group => exact check_open _
  · intro q h
    have a : Tests s :=
      ⟨fun v => h.yes (.mix v),fun c => checked (h.no (.same c)),
        fun c v => checked (h.no (.group c v))⟩
    obtain ⟨j,e⟩ := choose_slot T p a
    refine ⟨.stop j,fun b v k => ?_⟩
    have r : Fix (finalTable (B.game b) (s (game b v))) := h.yes (.game b v k)
    exact accept_fix (reached p e (w := fun i => pick ((B.game b).accept i)) r)

end Matching.Adversary.Arena.Paths

/-! MIX inspects a composition of every child. GROUP inspects a product.
The comparison for SAME uses the single homogeneous child. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {P : Palette D} {q : Demand D n} {s t : Ports D n}
  {u : Wires D (n+2)} {a : Act} {j k : Name n}

def sequence (v : I → Wire) : List I → Wire
  | [] => id
  | i :: l => v i ∘ sequence v l

def product (v : I → Wire) : List I → Wire
  | [] => off
  | i :: l => times (v i) (product v l)

def verify (v : Wire) (x y : Level) : Wire := times (check (x.mul y)) v

variable {v : I → Wire} {l : List I}

theorem sequence_shape (p : ∀ i, Shape (v i)) (l) : Shape (sequence v l) := by
  induction l with
  | nil => exact .direct
  | cons i _ h => exact (p i).comp h

theorem product_shape (p : ∀ i, Shape (v i)) (l) : Shape (product v l) := by
  induction l with
  | nil => exact .blank
  | cons i _ h => exact (p i).times h

theorem sequence_fix (p : ∀ i, Shape (v i)) (h : Fix (sequence v l)) :
    ∀ i ∈ l, Fix (v i) := by
  induction l with
  | nil => exact fun _ h => nomatch h
  | cons i l ih =>
    obtain ⟨a,b⟩ := comp_fixes (p i) (g := sequence v l) h
    exact List.forall_mem_cons.mpr ⟨a,ih b⟩

theorem sequence_live (p : ∀ i, Shape (v i)) (h : Live (sequence v l)) :
    ∀ i ∈ l, Live (v i) := by
  induction l with
  | nil => exact fun _ h => nomatch h
  | cons i l ih =>
    obtain ⟨a,b⟩ := comp_live (p i) (g := sequence v l) h
    exact List.forall_mem_cons.mpr ⟨a,ih b⟩

theorem product_cold (h : product v l one = one) : ∀ i ∈ l, v i one = one := by
  induction l with
  | nil => exact fun _ h => nomatch h
  | cons i l ih =>
    obtain ⟨a,b⟩ := (mul_cold _ _).mp h
    exact List.forall_mem_cons.mpr ⟨a,ih b⟩

theorem verify_shape {w} (p : Shape w) (x y) : Shape (verify w x y) :=
  (check_shape _).times p

theorem verify_open (w x y) : Open (verify w x y) :=
  fun h => check_open _ ((mul_cold _ _).mp h).1

theorem verified {w x y} (h : verify w x y one = one) :
    (x = one ∧ y = one) ∧ w one = one := by
  obtain ⟨a,b⟩ := (mul_cold _ _).mp h
  exact ⟨(mul_cold _ _).mp (checked a),b⟩

theorem sequence_id (p : ∀ i, v i = id) (l) : sequence v l = id := by
  induction l with
  | nil => rfl
  | cons i l h => rw [sequence,p i,h]; rfl

theorem product_unit (p : ∀ i, v i one = one) (l) : product v l one = one := by
  induction l with
  | nil => rfl
  | cons i l h => exact (mul_cold _ _).mpr ⟨p _,h⟩

end Matching.Adversary.Arena.Paths

/-! Table entries are shut if undefined. A defined entry checks both
successors, even if they coincide. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {P : Palette D} {q : Demand D n} {s t : Ports D n}
  {u : Wires D (n+2)} {a : Act} {j k : Name n}

abbrev Children (D : Type) := D × D → Wire

def entry (w : Children D) : Option (Bool → D × D) → Wire
  | none => off
  | some f => w (f true) ∘ w (f false)

def table (g : Game D) (a : Act) (x y : Port D) (w : Children D) : Wire :=
  feed x (fun i => feed y (fun j => entry w (g.next a i j)))

def allMix (P : Palette D) (x y : Port D) (w : Children D) : Wire :=
  diag x ∘ diag y ∘ sequence w P.pairs

variable {w : Children D} {o : Option (Bool → D × D)} {m : Mode D} {v : Env D n}
  {r : Row D n}

theorem entry_shape (p : ∀ i, Shape (w i)) (o) : Shape (entry w o) := by
  cases o with
  | none => exact .blank
  | some _ => exact (p _).comp (p _)

theorem entry_fix (p : ∀ i, Shape (w i)) (h : Fix (entry w o)) :
    ∃ f, o = some f ∧ ∀ b, Fix (w (f b)) := by
  cases o with
  | none => exact (fixed_never _ h).elim
  | some f =>
    obtain ⟨l,t⟩ := comp_fixes (p (f true)) (g := w (f false)) h
    exact ⟨f,rfl,fun b => by cases b; exact t; exact l⟩

theorem entry_live (p : ∀ i, Shape (w i)) (h : Live (entry w o)) : ∃ i, Live (w i) := by
  cases o with
  | none => exact (h.2 rfl).elim
  | some f => exact ⟨_,(comp_live (p (f true)) (g := w (f false)) h).1⟩

theorem table_shape (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : ∀ i, Shape (w i)) (g : Game D) (a) (r : Row D n) :
    Shape (table g a (s r) (t r) w) :=
  shape_feed b _ (fun _ => shape_feed c _ (fun _ => entry_shape p _))

theorem table_live (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : ∀ i, Shape (w i)) {g : Game D} (h : Live (table g a (s r) (t r) w)) :
    ∃ i, Live (w i) := by
  obtain ⟨_,_,l,_⟩ := trace_live b h
  obtain ⟨_,_,k,_⟩ := trace_live c l
  exact entry_live p k

theorem table_fix (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : ∀ i, Shape (w i)) (e : Selected s j) (d : Selected t k)
    {i : Bool} (h : Fix (table (B.game i) a (s (game i v)) (t (game i v)) w)) :
    ∃ f, (B.game i).next a (v j) (v k) = some f ∧ ∀ z, Fix (w (f z)) :=
  entry_fix p (reached c d (reached b e h))

theorem mixed_shape (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : ∀ i, Shape (w i)) (P : Palette D) (r : Row D n) :
    Shape (allMix P (s r) (t r) w) :=
  ((diag_gate b).shape _).comp (((diag_gate c).shape _).comp (sequence_shape p _))

theorem mixed_live (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : ∀ i, Shape (w i)) (h : Live (allMix P (s r) (t r) w)) : ∃ i, Live (w i) := by
  have l := (comp_live ((diag_gate b).shape r) h).2
  have z := (comp_live ((diag_gate c).shape r) l).2
  exact ⟨(B.ghost,B.ghost),sequence_live p z _ (P.covers _)⟩

theorem mixed_fix (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : ∀ i, Shape (w i)) (h : Fix (allMix P (s r) (t r) w)) :
    Fix (diag (s r)) ∧ Fix (diag (t r)) ∧ ∀ i, Fix (w i) := by
  obtain ⟨l,k⟩ := comp_fixes ((diag_gate b).shape r) h
  obtain ⟨j,z⟩ := comp_fixes ((diag_gate c).shape r) k
  exact ⟨l,j,fun i => sequence_fix p z i (P.covers _)⟩

end Matching.Adversary.Arena.Paths

/-! Assemble the seven families of calibrations and game tests
at a step. The extra factor x in both negative modes is essential. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {P : Palette D} {q : Demand D n} {s t : Ports D n}
  {u : Wires D (n+2)} {a : Act} {j k : Name n}

def stepAt [DecidableEq D] (B : Board D) (P : Palette D) (a : Act) :
    Mode D → Port D → Port D → Children D → Wire
  | .high, _, _, w | .low, _, _, w | .kill, _, _, w => w (B.ghost,B.ghost)
  | .mix, x, y, w => allMix P x y w
  | .same c, x, y, w => verify (w (c,c)) (other c x two) (other c y two)
  | .group c, x, y, w => verify (product w P.pairs) (paired c x) (paired c y)
  | .game b, x, y, w => table (B.game b) a x y w

def children (u : Wires D (n+2)) (r : Row D n) : Children D := fun i => u (more r i)

def step [DecidableEq D] (B : Board D) (P : Palette D) (a : Act)
    (s t : Ports D n) (u : Wires D (n+2)) : Wires D n :=
  fun r => stepAt B P a r.mode (s r) (t r) (children u r)

theorem more_constant (m : Mode D) (x : D) :
    more (n := n) ⟨m,constant x⟩ (x,x) = ⟨m,constant x⟩ := by
  unfold more
  congr 1
  funext i
  rcases i with _|i
  · rfl
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

theorem split (x : Env D (n+2)) : ∃ v i, x = bind v i := by
  refine ⟨x ∘ older,(x (some 0),x (some 1)),?_⟩
  funext i
  rcases i with _|i
  · rfl
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

theorem child_shape (p : Gate B u) (r : Row D n) (i) : Shape (children u r i) :=
  p.shape _

variable [DecidableEq D]

theorem step_shape (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : Gate B u) (r : Row D n) : Shape (step B P a s t u r) := by
  rcases r with ⟨m,v⟩
  cases m with
  | high | low | kill => exact p.shape _
  | mix => exact mixed_shape b c (child_shape p _) _ _
  | same => exact verify_shape (p.shape _) _ _
  | group => exact verify_shape (product_shape (child_shape p _) _) _ _
  | game => exact table_shape b c (child_shape p _) _ _ _

theorem step_negative {r} (h : Neg r) : Open (step B P a s t u r) := by
  cases h <;> exact verify_open _ _ _

theorem step_canonical (m : Mode D) (e : m = .high ∨ m = .low ∨ m = .kill) :
    step B P a s t u ⟨m,constant B.ghost⟩ = u ⟨m,constant B.ghost⟩ := by
  have h := congrArg u (more_constant (n := n) m B.ghost)
  rcases e with rfl|rfl|rfl <;> exact h

theorem step_transmit (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : Gate B u) {r w : Row D n} (k : Compare B r w) (h : Live (step B P a s t u r)) :
    Open (step B P a s t u w) := by
  cases k with
  | negative e => exact step_negative e
  | group | same => exact verify_open _ _ _
  | low =>
    unfold hi
    rw [step_canonical _ (Or.inl rfl)]
    unfold lo at h
    rw [step_canonical _ (Or.inr (Or.inl rfl))] at h
    exact p.transmit .low h
  | @high m z v =>
    unfold hi
    rw [step_canonical _ (Or.inl rfl)]
    have t' : ∃ i, Live (children u ⟨m,v⟩ i) := by
      cases z with
      | mix => exact mixed_live b c (child_shape p _) h
      | game => exact table_live b c (child_shape p _) h
    obtain ⟨i,l⟩ := t'
    exact p.transmit (.high z (bind v i)) l

end Matching.Adversary.Arena.Paths

/-! The child inherits all calibrations. It must also pass every
game profile reached from the parent's fixed choice of registers. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {P : Palette D} {q : Demand D n} {s t : Ports D n}
  {u : Wires D (n+2)} {a : Act} {j k : Name n}

def advance (B : Board D) (q : Demand D n) (a : Act) (j k : Name n) : Demand D (n+2) :=
  fun b v => ∃ x r z, q b x ∧ (B.game b).next a (x j) (x k) = some r ∧ v = bind x (r z)

def Forward (B : Board D) (q : Demand D n) (a : Act) (j k : Name n) (u : Wires D (n+2)) :=
  ∀ i v, q i v → ∃ f, (B.game i).next a (v j) (v k) = some f ∧
    ∀ z, Fix (u (game i (bind v (f z))))

theorem Forward.yes (d : Forward B q a j k u) {i v} (e : advance B q a j k i v) :
    Fix (u (game i v)) := by
  obtain ⟨x,r,z,h,l,rfl⟩ := e
  obtain ⟨f,m,t⟩ := d i x h
  cases Option.some.inj (l.symm.trans m)
  exact t _

theorem Forward.won (d : Forward B q a j k u) (e : Winning B (advance B q a j k)) :
    Winning B q := by
  obtain ⟨p,h⟩ := e
  refine ⟨.step a j k p,?_⟩
  intro b v r
  obtain ⟨f,m,_⟩ := d b v r
  exact ⟨f,m,fun z => h _ _ ⟨v,f,z,r,m,rfl⟩⟩

variable [DecidableEq D]

theorem at_same (h : Pass B q (step B P a s t u)) (c : D) :
    (other c (s (same c)) two = one ∧ other c (t (same c)) two = one) ∧
      u (same c) one = one := by
  obtain ⟨x,y⟩ := verified (h.no (.same c))
  refine ⟨x,?_⟩
  unfold same
  rw [← more_constant (n := n)]
  exact y

theorem at_group (h : Pass B q (step B P a s t u)) (c : D) (v : Env D n) :
    (paired c (s (group c v)) = one ∧ paired c (t (group c v)) = one) ∧
      ∀ i, u (group c (bind v i)) one = one := by
  obtain ⟨x,y⟩ := verified (h.no (.group c v))
  exact ⟨x,fun i => product_cold y i (P.covers i)⟩

theorem at_mix (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : Gate B u) (h : Pass B q (step B P a s t u)) (v : Env D n) :
    Fix (diag (s (mix v))) ∧ Fix (diag (t (mix v))) ∧
      ∀ i, Fix (u (mix (bind v i))) :=
  mixed_fix (P := P) (r := mix v) (w := children u (mix v)) b c (child_shape p (mix v)) (h.yes (.mix v))

theorem propagate (b : Circuit (Gate B) s) (c : Circuit (Gate B) t)
    (p : Gate B u) (h : Pass B q (step B P a s t u)) (d : Forward B q a j k u) :
    Pass B (advance B q a j k) u := by
  constructor
  · intro r l
    cases l with
    | high =>
      have y := h.yes .high
      unfold hi at *
      rw [step_canonical _ (Or.inl rfl)] at y
      exact y
    | low =>
      have y := h.yes .low
      unfold lo at *
      rw [step_canonical _ (Or.inr (Or.inl rfl))] at y
      exact y
    | mix v =>
      obtain ⟨w,i,rfl⟩ := split v
      exact (at_mix b c p h w).2.2 i
    | game _ _ e => exact d.yes e
  · intro r l
    cases l with
    | same x => exact (at_same h x).2
    | group x v =>
      obtain ⟨w,i,rfl⟩ := split v
      exact (at_group h x w).2 i
  · have y := h.close
    unfold kill at *
    rw [step_canonical _ (Or.inr (Or.inr rfl))] at y
    exact y

theorem step_gate (P : Palette D) (a : Act)
    (b : Circuit (Gate B) s) (c : Circuit (Gate B) t) (p : Gate B u) :
    Gate B (step B P a s t u) := by
  refine ⟨step_shape b c p,step_transmit b c p,?_⟩
  intro q h
  have tests : Tests s := ⟨fun v => (at_mix b c p h v).1,fun x => (at_same h x).1.1,
    fun x v => (at_group h x v).1.1⟩
  have testt : Tests t := ⟨fun v => (at_mix b c p h v).2.1,fun x => (at_same h x).1.2,
    fun x v => (at_group h x v).1.2⟩
  obtain ⟨j,e⟩ := choose_slot P.triple b tests
  obtain ⟨k,f⟩ := choose_slot P.triple c testt
  have d : Forward B q a j k u :=
    fun i v y => table_fix b c (child_shape p (game i v)) e f (h.yes (.game i v y))
  exact d.won (p.force _ (propagate b c p h d))

end Matching.Adversary.Arena.Paths
