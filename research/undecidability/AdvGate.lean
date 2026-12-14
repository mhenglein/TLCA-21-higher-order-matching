import AdvProbeView

/-! # Tracing a successful test to an input register -/

/-! Four possibilities for a unary computation on the three levels.
When a value is already above one it need not stay at the same level. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}

abbrev Wire := Level → Level
def off : Wire := fun _ => one
def boost : Wire
  | .one => one
  | .two | .big => big

def times (f g : Wire) : Wire := fun x => (f x).mul (g x)
def plus (f g : Wire) : Wire := fun x => (f x).add (g x)

inductive Shape : Wire → Prop where
  | blank : Shape off
  | direct : Shape id
  | raised : Shape boost
  | hot {f : Wire} : (∀ x, f x ≠ one) → Shape f

def Fix (f : Wire) := f one = one ∧ f two = two
def Open (f : Wire) := f two ≠ one
def Live (f : Wire) := f one = one ∧ Open f

variable {f g : Wire} {x y : Level}

theorem mul_cold (x y : Level) : x.mul y = one ↔ x = one ∧ y = one := by
  cases x <;> cases y <;> decide

theorem add_hot (x y : Level) : x.add y ≠ one := by cases x <;> cases y <;> decide

theorem boost_hot (p : x ≠ one) : boost x ≠ one := by
  cases x <;> first | contradiction | decide

theorem shape_fixed (x : Level) : Shape (fun _ => x) := by
  cases x with
  | one => exact .blank
  | two | big => exact .hot fun _ => by decide

theorem shape_plus (f g) : Shape (plus f g) := .hot fun _ => add_hot _ _

theorem shape_equal (s : Shape f) (e : g = f) : Shape g := e.symm ▸ s

theorem Shape.times (a : Shape f) (b : Shape g) : Shape (times f g) := by
  cases a with
  | hot k => exact .hot fun x p => k x ((mul_cold _ _).mp p).1
  | _ =>
    cases b with
    | hot k => exact .hot fun x p => k x ((mul_cold _ _).mp p).2
    | _ =>
      first
      | (apply shape_equal .blank; funext x; cases x <;> rfl)
      | (apply shape_equal .direct; funext x; cases x <;> rfl)
      | (apply shape_equal .raised; funext x; cases x <;> rfl)

theorem Shape.comp (a : Shape f) (b : Shape g) : Shape (f ∘ g) := by
  cases a with
  | blank => exact .blank
  | direct => exact b
  | hot k => exact .hot fun _ => k _
  | raised =>
    cases b with
    | blank => exact .blank
    | direct => exact .raised
    | hot k => exact .hot fun _ => boost_hot (k _)
    | raised =>
      have e : boost ∘ boost = boost := by funext x; cases x <;> rfl
      rw [e]
      exact .raised

theorem Fix.live (a : Fix f) : Live f := ⟨a.1,by rw [Open,a.2]; decide⟩

theorem Shape.fixed (s : Shape f) (h : Fix f) : f = id := by
  cases s with
  | blank | raised => cases h.2
  | direct => rfl
  | hot k => exact (k _ h.1).elim

theorem Shape.shut (s : Shape f) (h : ¬Open f) : f = off := by
  cases s with
  | blank => rfl
  | direct | raised => exact (h (by unfold Open; decide)).elim
  | hot k => exact (h (k _)).elim

theorem Shape.opens (s : Shape f) (p : Open f) (h : x ≠ one) : f x ≠ one := by
  cases s with
  | blank => exact (p rfl).elim
  | direct => exact h
  | raised => exact boost_hot h
  | hot k => exact k _

end Matching.Adversary.Arena.Paths

/-! Fixing both probes forces one factor in a product and every
factor in a composition. The single-probe comparisons are weaker. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}

variable {f g : Wire} {x : Level}

theorem id_fix : Fix id := ⟨rfl,rfl⟩

theorem fixed_never (x : Level) : ¬ Fix (fun _ => x) := by
  intro h
  cases h.1.symm.trans h.2

theorem mul_two (x y : Level) :
    x.mul y = two ↔ (x = two ∧ y = one) ∨ (x = one ∧ y = two) := by
  cases x <;> cases y <;> decide

theorem factors (p : Fix (times f g)) :
    (Fix f ∧ ¬Open g) ∨ (¬Open f ∧ Fix g) := by
  obtain ⟨u,v⟩ := (mul_cold _ _).mp p.1
  rcases (mul_two _ _).mp p.2 with ⟨x,y⟩|⟨x,y⟩
  · exact Or.inl ⟨⟨u,x⟩,fun k => k y⟩
  · exact Or.inr ⟨fun k => k x,⟨v,y⟩⟩

theorem comp_fixes (s : Shape f) (p : Fix (f ∘ g)) : Fix f ∧ Fix g := by
  cases s with
  | blank => cases p.2
  | direct => exact ⟨id_fix,p⟩
  | raised =>
    have k : boost (g two) = two := p.2
    cases e : g two <;> rw [e] at k <;> cases k
  | hot h => exact (h _ p.1).elim

theorem comp_opens (s : Shape f) (p : Open f) (q : Open g) : Open (f ∘ g) :=
  s.opens p q

theorem comp_cold (s : Shape f) (p : Open f) (q : (f ∘ g) one = one) :
    f one = one ∧ g one = one := by
  have h : g one = one := Classical.byContradiction fun k => s.opens p k q
  exact ⟨(congrArg f h.symm).trans q,h⟩

theorem comp_out (s : Shape f) (p : f x ≠ one) : Open f := by
  apply Classical.byContradiction
  intro h
  rw [s.shut h] at p
  exact p rfl

theorem comp_live (s : Shape f) (p : Live (f ∘ g)) : Live f ∧ Live g := by
  have a : Open f := comp_out s (x := g two) p.2
  obtain ⟨u,v⟩ := comp_cold s a p.1
  exact ⟨⟨u,a⟩,v,fun e => p.2 ((congrArg f e).trans u)⟩

theorem prod_hot : (f x).mul (g x) ≠ one ↔ f x ≠ one ∨ g x ≠ one := by
  rw [Ne,mul_cold]
  by_cases a : f x = one <;> simp [a]

theorem prod_live (p : Live (times f g)) : Live f ∨ Live g := by
  obtain ⟨u,v⟩ := (mul_cold _ _).mp p.1
  exact (prod_hot.mp p.2).imp (fun h => ⟨u,h⟩) (fun h => ⟨v,h⟩)

end Matching.Adversary.Arena.Paths

/-! A gate is a family of unary computations. The comparisons do not
require an input that is already hot to transfer between positive rows. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}

abbrev Demand (D : Type) (n : Nat) := Bool → Env D n → Prop
abbrev Wires (D : Type) (n : Nat) := Row D n → Wire
def constant (x : D) : Env D n := fun _ => x
def hi (B : Board D) : Row D n := ⟨.high,constant B.ghost⟩
def lo (B : Board D) : Row D n := ⟨.low,constant B.ghost⟩
def kill (B : Board D) : Row D n := ⟨.kill,constant B.ghost⟩
def mix (u : Env D n) : Row D n := ⟨.mix,u⟩
def game (b : Bool) (u : Env D n) : Row D n := ⟨.game b,u⟩
def same (c : D) : Row D n := ⟨.same c,constant c⟩
def group (c : D) (u : Env D n) : Row D n := ⟨.group c,u⟩

inductive Neg : Row D n → Prop where
  | same (c : D) : Neg (same c)
  | group (c : D) (u : Env D n) : Neg (group c u)

inductive Single : Mode D → Prop where
  | mix : Single .mix
  | game (b : Bool) : Single (.game b)

inductive Hit (B : Board D) (q : Demand D n) : Row D n → Prop where
  | high : Hit B q (hi B)
  | low : Hit B q (lo B)
  | mix (u : Env D n) : Hit B q (mix u)
  | game (i : Bool) (u : Env D n) : q i u → Hit B q (game i u)

def Winning (B : Board D) (q : Demand D n) :=
  ∃ p : Plan n, ∀ i u, q i u → plays (B.game i) p u

structure Pass (B : Board D) (q : Demand D n) (f : Wires D n) : Prop where
  yes : ∀ {r}, Hit B q r → Fix (f r)
  no : ∀ {r}, Neg r → f r one = one
  close : f (kill B) two = one

inductive Compare (B : Board D) : Row D n → Row D n → Prop where
  | negative {r} (p : Neg r) : Compare B (lo B) r
  | low : Compare B (lo B) (hi B)
  | high {m : Mode D} (s : Single m) (u : Env D n) :
      Compare B ⟨m,u⟩ (hi B)
  | group {m : Mode D} (s : Single m) (c : D) (u v : Env D n)
      (a : ∀ i, u i = c ↔ v i = c) : Compare B ⟨m,u⟩ (group c v)
  | same (c : D) : Compare B (mix (constant c)) (same c)

structure Gate (B : Board D) (f : Wires D n) : Prop where
  shape : ∀ r, Shape (f r)
  transmit : ∀ {r t}, Compare B r t → Live (f r) → Open (f t)
  force : ∀ q, Pass B q f → Winning B q

variable {B : Board D} {q : Demand D n} {f g : Wires D n}

theorem Gate.top (p : Gate B f) {r} (a : Hit B q r) (h : Live (f r)) :
    Open (f (hi B)) := by
  cases a with
  | high => exact h.2
  | low => exact p.transmit .low h
  | mix u => exact p.transmit (.high .mix u) h
  | game i u _ => exact p.transmit (.high (.game i) u) h

theorem gate_fixed (B : Board D) (x : Level) : Gate (n := n) B (fun _ _ => x) :=
  ⟨fun _ => shape_fixed x,fun _ h => h.2,
    fun _ h => (fixed_never x (h.yes .high)).elim⟩

theorem gate_id (B : Board D) : Gate (n := n) B (fun _ => id) :=
  ⟨fun _ => .direct,fun _ h => h.2,fun _ h => by cases h.close⟩

theorem gate_add (B : Board D) (f g : Wires D n) : Gate B (fun r => plus (f r) (g r)) :=
  ⟨fun _ => shape_plus _ _,
    fun _ _ => add_hot _ _,fun _ h => (add_hot _ _ (h.yes .high).1).elim⟩

end Matching.Adversary.Arena.Paths

/-! One factor works simultaneously in every required row. For
products it is picked at HIGH. For compositions it is picked at KILL. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {q : Demand D n} {f g : Wires D n}

theorem Gate.compose (p : Gate B f) (s : Gate B g) :
    Gate B (fun r => f r ∘ g r) := by
  constructor
  · exact fun _ => (p.shape _).comp (s.shape _)
  · intro r t k h
    obtain ⟨a,b⟩ := comp_live (p.shape _) h
    exact comp_opens (p.shape _) (p.transmit k a) (s.transmit k b)
  · intro q h
    have yes {r} (k : Hit B q r) := comp_fixes (p.shape _) (h.yes k)
    have no {r} (k : Neg r) := comp_cold (p.shape r)
      (p.transmit (.negative k) (yes .low).1.live) (g := g r) (h.no k)
    by_cases a : Open (f (kill B))
    · apply s.force q
      refine ⟨fun k => (yes k).2,fun k => (no k).2,?_⟩
      exact Classical.byContradiction fun b => comp_opens (p.shape _) a (g := g (kill B)) b h.close
    · exact p.force q ⟨fun k => (yes k).1,fun k => (no k).1,Classical.byContradiction a⟩

theorem Gate.product (p : Gate B f) (s : Gate B g) :
    Gate B (fun r => times (f r) (g r)) := by
  constructor
  · exact fun _ => (p.shape _).times (s.shape _)
  · intro r t k h
    exact prod_hot.mpr ((prod_live h).imp (p.transmit k) (s.transmit k))
  · intro q h
    have no {r} (k : Neg r) := (mul_cold _ _).mp (h.no k)
    have z := (mul_cold _ _).mp h.close
    rcases factors (h.yes .high) with ⟨_,b⟩|⟨a,_⟩
    · apply p.force q
      refine ⟨?_,fun k => (no k).1,z.1⟩
      intro r k
      rcases factors (h.yes k) with ⟨l,_⟩|⟨_,l⟩
      · exact l
      · exact (b (s.top k l.live)).elim
    · apply s.force q
      refine ⟨?_,fun k => (no k).2,z.2⟩
      intro r k
      rcases factors (h.yes k) with ⟨l,_⟩|⟨_,l⟩
      · exact (a (p.top k l.live)).elim
      · exact l

theorem combine {v : Formula (Row D n) I} (p : Circuit (Gate B) v)
    (w : I → Wires D n) (gates : ∀ i, Gate B (w i)) :
    Gate B (fun r x => v r (fun i => w i r x)) := by
  induction p with
  | fixed x => exact gate_fixed _ _
  | input i => exact gates i
  | add _ _ => exact gate_add _ _ _
  | mul _ _ a b => exact a.product b
  | apply k _ a => exact k.compose a

end Matching.Adversary.Arena.Paths

/-! Trace an input responsible for a change through a circuit.
At a fixed probe the selected input must itself fix both values. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}
variable {B : Board D} {q : Demand D n} {f g : Wires D n}

abbrev Port (I : Type) := (I → Level) → Level
def feed (v : Port I) (w : I → Wire) : Wire := fun x => v (fun i => w i x)
def diag (v : Port I) : Wire := feed v (fun _ => id)
def Active (v : Port I) (i : I) := ∀ x, x i ≠ one → v x ≠ one
def Eligible (v : Port I) (i : I) := v (fun _ => one) = one ∧ Active v i

variable {v : Formula (Row D n) I} {r : Row D n} {w : I → Wire}

theorem shape_feed (p : Circuit (Gate B) v) (r : Row D n)
    (h : ∀ i, Shape (w i)) : Shape (feed (v r) w) := by
  induction p with
  | fixed => exact shape_fixed _
  | input i => exact h i
  | add => exact shape_plus _ _
  | mul _ _ a b => exact a.times b
  | apply k _ a => exact (k.shape r).comp a

theorem cold_start (p : Circuit (Gate B) v) {x} (h : v r x = one) :
    v r (fun _ => one) = one := by
  induction p with
  | fixed => exact h
  | input => rfl
  | add => exact (add_hot _ _ h).elim
  | mul _ _ a b =>
    obtain ⟨u,t⟩ := (mul_cold _ _).mp h
    exact (mul_cold _ _).mpr ⟨a u,b t⟩
  | @apply g v k _ a =>
    by_cases l : Open (g r)
    · have e : v r x = one := Classical.byContradiction fun s => (k.shape _).opens l s h
      exact (congrArg (g r) ((a e).trans e.symm)).trans h
    · dsimp only
      rw [(k.shape _).shut l]
      rfl

theorem trace_live (p : Circuit (Gate B) v) (h : Live (feed (v r) w)) :
    ∃ i, Active (v r) i ∧ Live (w i) ∧ (Fix (feed (v r) w) → Fix (w i)) := by
  induction p with
  | fixed => exact (h.2 h.1).elim
  | input i => exact ⟨i,fun _ k => k,h,id⟩
  | add => exact (add_hot _ _ h.1).elim
  | @mul u v _ _ a b =>
    rcases prod_live (f := feed (u r) w) (g := feed (v r) w) h with l|l
    · obtain ⟨i,x,y,z⟩ := a l
      refine ⟨i,fun s k e => x s k ((mul_cold _ _).mp e).1,y,fun e => z ?_⟩
      rcases factors (f := feed (u r) w) (g := feed (v r) w) e with ⟨q,_⟩|⟨q,_⟩
      · exact q
      · exact (q l.2).elim
    · obtain ⟨i,x,y,z⟩ := b l
      refine ⟨i,fun s k e => x s k ((mul_cold _ _).mp e).2,y,fun e => z ?_⟩
      rcases factors (f := feed (u r) w) (g := feed (v r) w) e with ⟨_,q⟩|⟨_,q⟩
      · exact (q l.2).elim
      · exact q
  | @apply g v k _ a =>
    obtain ⟨u,t⟩ := comp_live (k.shape r) (g := feed (v r) w) h
    obtain ⟨i,x,y,z⟩ := a t
    exact ⟨i,fun s l => (k.shape _).opens u.2 (x s l),y,
      fun e => z (comp_fixes (k.shape r) (g := feed (v r) w) e).2⟩

theorem trace_fix (p : Circuit (Gate B) v) (h : Fix (feed (v r) w)) :
    ∃ i, Eligible (v r) i ∧ Fix (w i) := by
  obtain ⟨i,k,_,t⟩ := trace_live p h.live
  exact ⟨i,⟨cold_start p h.1,k⟩,t h⟩

theorem diag_gate (p : Circuit (Gate B) v) : Gate B (fun r => diag (v r)) :=
  combine p (fun _ _ => id) (fun _ => gate_id B)

end Matching.Adversary.Arena.Paths

/-! Restrict the colour test to a chosen triple. This fixes one
position. Binary recolourings extend it to the entire palette. -/
namespace Matching.Adversary.Arena.Paths

open Probe
open Probe.Level (one two big)
variable {D I R : Type} {n d : Nat}

open Colours (Hue Pattern)

structure Triple (D : Type) where
  put : Hue → D
  get : D → Hue
  cancel : ∀ i, get (put i) = i

def subsetTriple (m : Nat) : Triple (Fin (m+3)) where
  put i := ⟨i.val,by omega⟩
  get d := if h : d.val < 3 then ⟨d.val,h⟩ else 0
  cancel i := by simp [i.isLt]

structure Rule (f : Env D n → D) : Prop where
  agrees : ∀ c, f (constant c) = c
  depends : ∀ u v c, f u = c → (∀ i, u i = c ↔ v i = c) → f v = c

variable (t : Triple D) {f : Env D n → D}

theorem Triple.inject {a b : Hue} : t.put a = t.put b ↔ a = b :=
  ⟨fun e => (t.cancel a).symm.trans ((congrArg t.get e).trans (t.cancel b)),congrArg _⟩

theorem Triple.other (c : D) : ∃ i, t.put i ≠ c := by
  by_cases h : t.put 0 = c
  · exact ⟨1,fun e => (show (1 : Hue) ≠ 0 by decide) ((t.inject).mp (e.trans h.symm))⟩
  · exact ⟨0,h⟩

include t in
theorem Rule.range (p : Rule f) (u) : ∃ i, u i = f u := by
  apply Classical.byContradiction
  intro h
  obtain ⟨i,a⟩ := t.other (f u)
  have e := p.depends u (constant (t.put i)) (f u) rfl
    (fun j => iff_of_false (fun k => h ⟨j,k⟩) a)
  exact a ((p.agrees _).symm.trans e)

def serial (u : Env D n) : Fin (n+1) → D :=
  Fin.cases (u none) (fun i => u (some i))

def index : Name n → Fin (n+1)
  | none => 0
  | some i => i.succ

theorem serial_index (u : Env D n) (i : Name n) : serial u (index i) = u i := by
  cases i <;> rfl

def paint (x : Pattern (n+1)) : Env D n := fun i => t.put (x (index i))

def restrict (f : Env D n → D) (x : Pattern (n+1)) := t.get (f (paint t x))

theorem Rule.inside (p : Rule f) (x : Pattern (n+1)) :
    t.put (restrict t f x) = f (paint t x) := by
  obtain ⟨i,e⟩ := p.range t (paint t x)
  unfold restrict
  rw [← e,paint,t.cancel]

theorem Rule.triple (p : Rule f) : Colours.Law (restrict t f) where
  agrees c := by
    apply t.inject.mp
    rw [p.inside]
    exact p.agrees _
  depends u v c h k := by
    apply t.inject.mp
    rw [p.inside]
    apply p.depends (paint t u)
    · rw [← p.inside t u,h]
    · exact fun i => t.inject.trans ((k _).trans t.inject.symm)

theorem Rule.chosen (p : Rule f) : ∃ i, ∀ x : Env Hue n,
    f (moveNames t.put x) = t.put (x i) := by
  obtain ⟨j,h⟩ := Colours.position (p.triple t)
  have a (x : Env Hue n) : f (moveNames t.put x) = t.put (serial x j) := by
    have e : moveNames t.put x = paint t (serial x) := by
      funext i
      exact congrArg t.put (serial_index _ _).symm
    rw [e,← p.inside t (serial x),h]
  cases j using Fin.cases with
  | zero => exact ⟨none,a⟩
  | succ i => exact ⟨some i,a⟩

include t in
theorem Rule.position (p : Rule f) : ∃ i, ∀ u, f u = u i := by
  classical
  obtain ⟨i,h⟩ := p.chosen t
  refine ⟨i,fun u => ?_⟩
  obtain ⟨a,k⟩ := t.other (u i)
  let v : Env D n := fun j => if u j = u i then u i else t.put a
  have g : f v ≠ t.put a := by
    intro e
    obtain ⟨b,z⟩ := t.other (t.put a)
    let x : Env Hue n := fun j => if u j = u i then b else a
    have l := p.depends v (moveNames t.put x) (t.put a) e (by
      intro j
      by_cases q : u j = u i <;> simp [v,x,q,moveNames,k.symm,z])
    rw [h] at l
    simp only [x,if_pos rfl] at l
    exact z l
  have e : f v = u i := by
    obtain ⟨j,l⟩ := p.range t v
    unfold v at l
    split at l
    · exact l.symm
    · exact (g l.symm).elim
  apply p.depends v u _ e
  intro j
  by_cases q : u j = u i <;> simp [v,q,k]

end Matching.Adversary.Arena.Paths
