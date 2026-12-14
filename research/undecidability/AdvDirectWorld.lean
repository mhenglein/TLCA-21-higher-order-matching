import AdvDirectPolynomial
import AdvControl

/-! # Direct results under arbitrary binders

A world has n named registers and I independent positive numbers. We
can enlarge either supply and rename older entries. A ground value
follows one tape coordinate plus a uniform offset, up to the cap.
We retain its exact capped value as well as a circuit agreeing on
small outputs. The exact part makes repeated calls compositional. -/

namespace Matching.Adversary.Direct

open Probe Arena Arena.Paths Arena.Code
open Probe.Level (one two big)
open Powers (Model count offset Tape Counts dark black)
open Trim (o U C A)
open Trace (Base)
variable {I J K : Type} {d n m l : Nat} {a b : Ty} {Γ : Ctx}
variable {B : Board (Fin d)}

abbrev TestRow (d n : Nat) := Row (Fin d) n
abbrev Place (d n : Nat) (I : Type) := Point (TestRow d n) I
abbrev Values (d n : Nat) (I : Type) (a : Ty) := Probe.Family (TestRow d n) I a
abbrev Expr (d n : Nat) (I : Type) := Formula (TestRow d n) I

def Tracked (B : Board (Fin d)) (v : Expr d n I) :=
  ∃ w, FormulaOk B w ∧ ∀ r x, Agrees (v r x) (w r x)

variable {v w : Expr d n I}

theorem tracked_of_ok (p : FormulaOk B v) : Tracked B v :=
  ⟨v,p,fun _ _ => .refl _⟩

theorem Tracked.add (p : Tracked B v) (q : Tracked B w) :
    Tracked B (fun r x => (v r x).add (w r x)) := by
  obtain ⟨_,h,e⟩ := p
  obtain ⟨_,k,s⟩ := q
  exact ⟨_,⟨.add h.circuit k.circuit,fun r => (h.poly r).add (k.poly r)⟩,
    fun r x => (e r x).add (s r x)⟩

theorem Tracked.mul (p : Tracked B v) (q : Tracked B w) :
    Tracked B (fun r x => (v r x).mul (w r x)) := by
  obtain ⟨_,h,e⟩ := p
  obtain ⟨_,k,s⟩ := q
  exact ⟨_,⟨.mul h.circuit k.circuit,fun r => (h.poly r).mul (k.poly r)⟩,
    fun r x => (e r x).mul (s r x)⟩

def Weight (B : Board (Fin d)) (c : Place d n I → Nat) :=
  (∀ z, c z = 0) ∨ ∃ f, Tracked (n := n) (I := I) B f ∧
    ∀ z, min (c z) 3 = (f z.1 (grades z.2)).num

variable {c e : Place d n I → Nat}

theorem Weight.fixed (k : Nat) : Weight B (n := n) (I := I) (fun _ => k) := by
  by_cases h : k = 0
  · exact .inl (fun _ => h)
  · exact .inr ⟨_,tracked_of_ok (.fixed (Level.of k)),
      fun _ => (Level.truncate (n := k) (by omega)).symm⟩

theorem Weight.add (p : Weight B c) (q : Weight B e) :
    Weight B (fun z => c z + e z) := by
  rcases p with a|⟨f,h,a⟩
  · simpa only [a,Nat.zero_add] using q
  rcases q with b|⟨g,k,b⟩
  · simp only [b,Nat.add_zero]
    exact .inr ⟨f,h,a⟩
  refine .inr ⟨_,h.add k,fun z => ?_⟩
  dsimp only
  rw [Level.add_num,← a,← b]
  omega

theorem Weight.mul (p : Weight B c) (q : Weight B e) :
    Weight B (fun z => c z * e z) := by
  rcases p with a|⟨f,h,a⟩
  · exact .inl (fun z => by simp only [a,Nat.zero_mul])
  rcases q with b|⟨g,k,b⟩
  · exact .inl (fun z => by simp only [b,Nat.mul_zero])
  refine .inr ⟨_,h.mul k,fun z => ?_⟩
  rw [Level.mul_num]
  exact min_mul ((a z).trans (Nat.min_eq_left (Level.bound _)).symm)
    ((b z).trans (Nat.min_eq_left (Level.bound _)).symm)

def Follows (B : Board (Fin d)) (v : Values d n I o) :=
  ∃ (j : Nat) (c : Place d n I → Nat), Weight B c ∧
    ∀ z t, cap (v z t) = cap (offset (c z) (t j))

theorem Follows.like {x y : Values d n I o} (h : Follows B x)
    (p : ∀ z t, cap (y z t) = cap (x z t)) : Follows B y := by
  obtain ⟨i,c,k,e⟩ := h
  exact ⟨i,c,k,fun z t => (p z t).trans (e z t)⟩

theorem Follows.move {x : Values d n I o} (h : Follows B x) (p : Weight B c) :
    Follows B (fun z t => offset (c z) (x z t)) := by
  obtain ⟨i,w,k,e⟩ := h
  exact ⟨i,_,p.add k,fun z t =>
    (cap_shift (e z t) rfl).trans (congrArg cap (Powers.offset_add _ _ _))⟩

theorem dead : Follows (n := n) (I := I) B (fun _ _ => none) := by
  refine ⟨0,_,.fixed 3,fun z t => ?_⟩
  change 3 = cap (offset 3 (t 0))
  rw [cap_offset]
  omega

structure Change (n : Nat) (I : Type) (m : Nat) (J : Type) where
  slots : Index n m
  pars : I → J
  tape : Nat → Nat

def Change.same (n : Nat) (I : Type) : Change n I n I := ⟨idIndex n,id,id⟩

def Change.thenDo (f : Change n I m J) (g : Change m J l K) : Change n I l K :=
  ⟨compIndex f.slots g.slots,g.pars ∘ f.pars,g.tape ∘ f.tape⟩

def restrict (f : Change n I m J) (z : Place d m J) : Place d n I :=
  (pull f.slots z.1,z.2 ∘ f.pars)

def along (v : Values d n I a) (f : Change n I m J) : Values d m J a :=
  fun z t => v (restrict f z) (t ∘ f.tape)

theorem no_change (v : Values d n I a) : along v (.same n I) = v := by
  funext z t
  simp only [along,Change.same,restrict,pull_id,Function.comp_id]

theorem compose (v : Values d n I a) (f : Change n I m J) (g : Change m J l K) :
    along (along v f) g = along v (f.thenDo g) := by
  funext z t
  simp only [along,restrict,Change.thenDo,pull_comp]
  rfl

def Good (B : Board (Fin d)) {n : Nat} {I : Type} : (a : Ty) → Values d n I a → Prop
  | .atom _, v => ∀ {m J} (f : Change n I m J), Follows B (along v f)
  | .arr a b, v => ∀ {m J} (f : Change n I m J) (x : Values d m J a),
      Local a x → Good B a x → Good B b (fun z t => along v f z t (x z t))

structure Safe (B : Board (Fin d)) (a : Ty) (v : Values d n I a) : Prop where
  defn : Local a v
  good : Good B a v

theorem Safe.change {v : Values d n I a} (h : Safe B a v) (f : Change n I m J) :
    Safe B a (along v f) := by
  refine ⟨fun z t => h.defn _ _,?_⟩
  cases a with
  | atom i =>
    intro l K g
    have e := compose v f g
    exact Eq.mpr (congrArg (fun w : Values d l K (.atom i) => Follows B w) e) (h.good _)
  | arr =>
    intro l K g
    rw [compose]
    exact h.good _

theorem Safe.app {v : Values d n I (a ⇒ b)} {x : Values d n I a}
    (h : Safe B (a ⇒ b) v) (k : Safe B a x) :
    Safe B b (fun z t => v z t (x z t)) := by
  have p := h.good (.same _ _) x k.defn k.good
  rw [no_change] at p
  exact ⟨fun z t => realizes.app (h.defn z t) (k.defn z t),p⟩

theorem Safe.base {x : Values d n I o} (h : Safe B o x) : Follows B x :=
  no_change x ▸ h.good (.same _ _)

theorem bottom (a : Ty) : Good (n := n) (I := I) B a (fun _ _ => black a) := by
  induction a generalizing n I with
  | atom => exact fun _ => dead
  | arr _ _ _ h => exact fun _ _ _ _ => h

theorem term (u : Tm Γ a) (e : Place d n I → Tape → Assignment Counts Γ)
    (h : ∀ {b} (i : Var Γ b), Safe B b (fun z t => e z t i)) :
    Safe B a (fun z t => eval dark (e z t) u) := by
  induction u generalizing n I with
  | var i => exact h i
  | con => exact ⟨fun _ _ => ⟨.con 0,rfl⟩,bottom _⟩
  | app _ _ p q => exact (p e h).app (q e h)
  | @lam a Γ b u ih =>
    constructor
    · intro z t
      let σ : Sub Γ [o,U] := fun i => Classical.choose ((h i).defn z t)
      refine ⟨sub σ (.lam u),?_⟩
      rw [eval_sub]
      congr 1
      funext _ i
      exact Classical.choose_spec ((h i).defn z t)
    · intro m J f x k l
      refine (ih (fun z t => extend (a := a) (x z t)
        (e (restrict f z) (t ∘ f.tape))) ?_).good
      intro _ i
      cases i with
      | vz => exact ⟨k,l⟩
      | vs i => exact (h i).change f

/-! Observations only need one world at a time. The change of world
comes before choosing the test function and the endpoint. -/

theorem endpoint (i : Nat) : Safe B (n := n) (I := I) o (fun _ t => t i) :=
  ⟨fun _ _ => regular_ground _,fun f => ⟨f.tape i,_,.fixed 0,
    fun z t => by simp only [along,Function.comp_apply,Powers.offset_zero]⟩⟩

theorem next : Safe B (n := n) (I := I) U (fun _ _ => Powers.up) := by
  have p : Powers.up = offset 1 := by
    funext x
    cases x <;> simp [Powers.up,offset,Nat.add_comm]
  refine ⟨fun _ _ => ⟨.var (.vs .vz),rfl⟩,?_⟩
  rw [p]
  intro m J f x a h l K g
  exact (h g).move (.fixed 1)

theorem identity : Safe B (n := n) (I := I) U (fun _ _ => id) :=
  ⟨fun _ _ => ⟨.lam (.var .vz),rfl⟩,fun _ _ _ h => h⟩

def fresh (n : Nat) (I : Type) : Change n I n I := ⟨idIndex n,id,Nat.succ⟩

theorem shift_tape {v : Values d n I a} (h : Safe B a v) :
    Safe B a (fun z t => v z (t ∘ Nat.succ)) := by
  have p : along v (fresh n I) = fun z t => v z (t ∘ Nat.succ) := by
    funext z t
    simp only [along,restrict,fresh,pull_id,Function.comp_id]
  exact p ▸ h.change (fresh n I)

theorem unary {v : Values d n I U} (h : Safe B U v) :
    (∃ w, Follows B w ∧ ∀ z t x, cap (v z t x) = cap (w z t)) ∨
    ∃ c, Weight B c ∧ ∀ z t x, cap (v z t x) = cap (offset (c z) x) := by
  obtain ⟨i,c,p,q⟩ := ((shift_tape h).app (endpoint 0)).base
  cases i with
  | zero => exact .inr ⟨c,p,fun z t x => q z (Powers.front x t)⟩
  | succ j =>
    exact .inl ⟨fun z t => offset (c z) (t j),⟨j,c,p,fun _ _ => rfl⟩,
      fun z t x => q z (Powers.front x t)⟩

def Tested (B : Board (Fin d)) (v : Values d n I C) :=
  ∀ {f x}, Safe B U f → Safe B o x → Follows B (fun z t => v z t (f z t) (x z t))

theorem goodC {v : Values d n I C}
    (p : ∀ {m J} (f : Change n I m J), Tested B (along v f)) : Good B C v := by
  intro m J f y a b l K g x s r k H q
  have r' := p ((f.thenDo g).thenDo q) ((Safe.mk a b).change (g.thenDo q)) ((Safe.mk s r).change q)
  rw [← compose,← compose,← compose] at r'
  exact r'

theorem powers {v : Values d n I C} {w : Expr d n I}
    (p : Tracked B w) (h : Delivers v w) : Tested B v := by
  intro f x a b
  rcases unary a with ⟨y,k,e⟩|⟨c,k,e⟩
  · apply k.like
    intro z t
    obtain ⟨⟨i,hi⟩,q,_⟩ := h z t
    dsimp only at q ⊢
    rw [q]
    cases i with
    | zero => cases hi
    | succ => exact e z t _
  · let cost (z : Place d n I) := (w z.1 (grades z.2)).num
    have j : Weight B cost := .inr ⟨w,p,fun z => Nat.min_eq_left (Level.bound _)⟩
    apply (b.base.move (j.mul k)).like
    intro z t
    obtain ⟨i,q,r⟩ := h z t
    rw [q]
    apply (cap_iterate _ _ (e z t) i.val (x z t)).trans
    apply cap_shift rfl
    apply min_mul _ rfl
    exact (grade_num i).symm.trans ((congrArg Level.num r).trans
      (Nat.min_eq_left (Level.bound _)).symm)

theorem input (i : I) : Safe (n := n) B C (fun z _ => count (z.2 i).val) :=
  ⟨fun _ _ => closed_regular (count_closed _),goodC fun f =>
    powers (tracked_of_ok (.input (f.pars i))) (fun z _ => ⟨z.2 (f.pars i),rfl,rfl⟩)⟩

theorem positive (i : Pos) : Safe (n := n) (I := I) B C (fun _ _ => count i.val) :=
  ⟨fun _ _ => closed_regular (count_closed _),goodC fun _ =>
    powers (tracked_of_ok (.fixed (grade i))) (fun _ _ => ⟨i,rfl,rfl⟩)⟩

/-! Inspect a value at a fresh tape endpoint before treating it as
numerical. A single genuine positive value rules out all three failures
over the whole family, even at fresh slots and numeral inputs. -/

variable {p : Values d n I C}

def Numeric (B : Board (Fin d)) (p : Values d n I C) :=
  ∃ f, Tracked B f ∧ Delivers p f

theorem read_weight (h : Safe B C p) (a : Clear p) :
    ∃ c, Weight B c ∧ ∀ z t, cap (p z t Powers.up (some 0)) = min (c z) 3 := by
  obtain ⟨j,c,k,q⟩ := ((shift_tape (h.app next)).app (endpoint 0)).base
  cases j with
  | zero => exact ⟨c,k,fun z t => q z (Powers.front (some 0) t)⟩
  | succ j =>
    refine ⟨_,.fixed 3,fun z t => ?_⟩
    have s : cap (p z t Powers.up none) = cap (offset (c z) (t j)) :=
      q z (Powers.front none t)
    apply (show cap (p z t Powers.up (some 0)) = cap (offset (c z) (t j))
      from q z (Powers.front (some 0) t)).trans
    obtain ⟨i,e⟩ := a z t
    rw [e,count_bottom] at s
    exact s.symm

theorem inspect (h : Safe B C p) :
    (∃ w, Follows B w ∧ ∀ z t x, cap (p z t id x) = cap (w z t)) ∨
    (∃ c : Place d n I → Nat, (∀ z, 0 < c z) ∧ ∀ z t x,
      cap (p z t id x) = cap (offset (c z) x)) ∨
    (∀ z t, p z t = count 0) ∨ Numeric B p := by
  rcases unary (h.app identity) with k|⟨c,k,e⟩
  · exact .inl k
  right
  rcases k with l|⟨u,_,q⟩
  · right
    have a : Clear p := by
      intro z t
      have r (x) : cap (p z t id x) = cap x := by
        apply (e z t x).trans
        erw [l,Powers.offset_zero]
      exact iterator (h.defn z t) (cap_small (r _) (by decide)) (cap_small (r _) (by decide))
    obtain ⟨g,b,q⟩ := read_weight h a
    rcases b with m|⟨w,j,s⟩
    · left
      intro z t
      obtain ⟨i,r⟩ := a z t
      have y := q z t
      rw [r,read_count,m,cap] at y
      rw [r,show i = 0 by omega]
    · refine .inr ⟨w,j,fun z t => ?_⟩
      obtain ⟨i,r⟩ := a z t
      have y := (q z t).trans (s z)
      rw [r,read_count,cap] at y
      have := (w z.1 (grades z.2)).positive
      have m : 0 < i := by omega
      exact ⟨⟨i,m⟩,r,Level.inj ((Level.truncate m).trans y)⟩
  · refine .inl ⟨c,fun z => ?_,e⟩
    have := (u z.1 (grades z.2)).positive
    have := q z
    omega

theorem from_sample (h : Safe B C p) {z t} {i : Pos} (e : p z t = count i.val) :
    Numeric B p := by
  rcases inspect h with ⟨_,_,k⟩|⟨c,k,r⟩|k|k
  · have a := (k z t (some 0)).trans (k z t (some 1)).symm
    rw [e,id_count,id_count] at a
    cases a
  · have a := r z t (some 0)
    rw [e,id_count,cap_offset,cap] at a
    have := k z
    change 0 = min (c z + 0) 3 at a
    omega
  · have a := congrFun (congrFun (e.symm.trans (k z t)) Powers.up) (some 0)
    rw [read_count,read_count] at a
    exact (Nat.ne_of_gt i.property (Option.some.inj a)).elim
  · exact k

theorem checked {u : Values d n I C} (h : Safe B C p)
    (body : Numeric B p → Tested B u) :
    Tested B (fun z t => test (p z t) (u z t)) := by
  rcases inspect h with ⟨_,a,b⟩|⟨c,k,e⟩|l|⟨f,r,q⟩
  · exact fun _ _ => a.like (fun z t => b z t _)
  · intro y x _ _
    apply dead.like
    intro z t
    apply (cap_iterate _ _ (e z t) 3 (p z t (fun _ => u z t (y z t) (x z t))
      (x z t))).trans
    erw [cap_offset]
    change _ = 3
    have := k z
    omega
  · simp only [l,test_zero]
    exact fun _ b => b.base
  · have a : (fun z t => test (p z t) (u z t)) = u := by
      funext z t
      obtain ⟨i,b,_⟩ := q z t
      rw [b,test_pos]
    rw [a]
    intro _ _ a b
    exact body ⟨f,r,q⟩ a b

end Matching.Adversary.Direct
