import AdvProbeIterator

/-! # From typed arguments to numerical circuits -/

/-! A ground result has a fixed endpoint and a uniform numerical cost.
Each value used as a function argument must also be definable at that
point. This extra condition rules out exotic function-space elements. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape)
open Arena (Data Language Row)
variable {R I D : Type} {G : Gates R} {a b : Ty} {n : Nat} {Γ Δ : Ctx}

abbrev Family (R I : Type) (a : Ty) := Point R I → Tape → Model a

def Ground (G : Gates R) (v : Family R I o) :=
  ∃ (j : Nat) (c : Point R I → Nat), Cost G c ∧
    ∀ z t, cap (v z t) = cap (offset (c z) (t j))

def Local (a : Ty) (v : Family R I a) := ∀ z t, regular a (v z t)

def Good (G : Gates R) : (a : Ty) → Family R I a → Prop
  | .atom _, v => Ground G v
  | .arr a b, f => ∀ (ρ : Nat → Nat) (x : Family R I a), Local a x → Good G a x →
      Good G b (fun z t => f z (t ∘ ρ) (x z t))

structure Safe (G : Gates R) (a : Ty) (v : Family R I a) : Prop where
  localDef : Local a v
  good : Good G a v

theorem Safe.rename {u : Family R I a} (h : Safe G a u) (ρ : Nat → Nat) :
    Safe G a (fun z t => u z (t ∘ ρ)) := by
  refine ⟨fun z _ => h.localDef z _,?_⟩
  cases a with
  | atom =>
    obtain ⟨j,c,k,p⟩ := h.good
    exact ⟨ρ j,c,k,fun z _ => p z _⟩
  | arr => exact fun τ => h.good (τ ∘ ρ)

theorem Safe.app {f : Family R I (a ⇒ b)} {x : Family R I a}
    (h : Safe G (a ⇒ b) f) (p : Safe G a x) :
    Safe G b (fun z t => f z t (x z t)) :=
  ⟨fun z t => realizes.app (h.localDef z t) (p.localDef z t),h.good id _ p.localDef p.good⟩

theorem bottom (a : Ty) : Good G (I := I) a (fun _ _ => Powers.black a) := by
  induction a with
  | atom =>
    refine ⟨0,fun _ => 3,.fixed 3,fun z t => ?_⟩
    change 3 = cap (offset 3 (t 0))
    rw [cap_offset]
    omega
  | arr _ _ _ h => exact fun _ _ _ _ => h

theorem endpoint (i : Nat) : Safe G (I := I) o (fun _ t => t i) :=
  ⟨fun _ _ => regular_ground _,0+i,fun _ => 0,.fixed 0,
    fun _ t => by simp [Powers.offset_zero]⟩

theorem Ground.move {v : Family R I o} (p : Ground G v) {c : Point R I → Nat} (q : Cost G c) :
    Ground G (fun z t => offset (c z) (v z t)) := by
  obtain ⟨i,w,k,e⟩ := p
  refine ⟨i,_,q.add k,fun z t => ?_⟩
  exact (cap_shift (e z t) rfl).trans (congrArg cap (Powers.offset_add _ _ _))

theorem next : Safe G (I := I) U (fun _ _ => Powers.up) := by
  have p : Powers.up = offset 1 := by
    funext x
    cases x <;> simp [Powers.up,offset,Nat.add_comm]
  refine ⟨fun _ _ => ⟨.var (.vs .vz),rfl⟩,?_⟩
  rw [p]
  exact fun _ _ _ h => Ground.move h (.fixed 1)

theorem identity : Safe G (I := I) U (fun _ _ => id) :=
  ⟨fun _ _ => ⟨.lam (.var .vz),rfl⟩,fun _ _ _ k => k⟩

def Silent (G : Gates R) (v : Family R I U) :=
  ∃ u, Ground G u ∧ ∀ z t x, cap (v z t x) = cap (u z t)

def Moves (G : Gates R) (v : Family R I U) :=
  ∃ c, Cost G c ∧ ∀ z t x, cap (v z t x) = cap (offset (c z) x)

theorem unary {v : Family R I U} (h : Safe G U v) : Silent G v ∨ Moves G v := by
  have k := (h.rename Nat.succ).app (endpoint 0)
  obtain ⟨i,c,p,q⟩ := k.good
  cases i with
  | zero => exact Or.inr ⟨c,p,fun z t x => q z (Powers.front x t)⟩
  | succ j =>
    exact Or.inl ⟨fun z t => offset (c z) (t j),⟨j,c,p,fun _ _ => rfl⟩,
      fun z t x => q z (Powers.front x t)⟩

end Matching.Adversary.Probe

/-! Powers of a unary family stay uniform. Their exponent may
depend on the tape as long as its capped value is uniform. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape count power)
open Trace (Base)
open Arena (Data Language Row)
variable {R I J D : Type} {G : Gates R} {a b : Ty} {n d : Nat} {Γ Δ : Ctx}

theorem Ground.like {u v : Family R I o} (p : Ground G u)
    (h : ∀ z t, cap (v z t) = cap (u z t)) : Ground G v := by
  obtain ⟨j,c,k,f⟩ := p
  exact ⟨j,c,k,fun z t => (h z t).trans (f z t)⟩

theorem Ground.rename {u : Family R I o} (p : Ground G u) (ρ : Nat → Nat) :
    Ground G (fun z t => u z (t ∘ ρ)) := by
  obtain ⟨j,c,k,f⟩ := p
  exact ⟨ρ j,c,k,fun z _ => f z _⟩

theorem Level.inj {x y : Level} (h : x.num = y.num) : x = y :=
  x.onto.symm.trans ((congrArg Level.of h).trans y.onto)

def Delivers (v : Family R I C) (f : Formula R I) :=
  ∀ z t, ∃ x : Pos, v z t = count x.val ∧ grade x = f z.1 (grades z.2)

theorem iterates {v : Family R I C} {f : Formula R I}
    (h : Delivers v f) (p : Circuit G f) : Safe G C v := by
  constructor
  · intro z t
    obtain ⟨x,e,_⟩ := h z t
    rw [e]
    exact closed_regular (count_closed _)
  intro τ u l g ρ x _ b
  have a : Safe G U u := ⟨l,g⟩
  rcases unary (a.rename ρ) with ⟨w,k,e⟩|⟨c,k,e⟩
  · apply k.like
    intro z t
    obtain ⟨⟨i,hi⟩,q,_⟩ := h z ((t ∘ ρ) ∘ τ)
    dsimp only at q ⊢
    rw [q]
    cases i with
    | zero => cases hi
    | succ i => exact e z t _
  · let u' (z : Point R I) := f z.1 (grades z.2)
    have j : Cost G (fun z => (u' z).num) :=
      Or.inr ⟨u',⟨f,p,fun _ => rfl⟩,fun z => Nat.min_eq_left (u' z).bound⟩
    apply (Ground.move b (j.mul k)).like
    intro z t
    obtain ⟨i,q,r⟩ := h z ((t ∘ ρ) ∘ τ)
    dsimp only
    rw [q]
    apply (cap_iterate _ _ (e z t) i.val (x z t)).trans
    apply cap_shift rfl
    apply min_mul _ rfl
    exact (grade_num i).symm.trans ((congrArg Level.num r).trans (Nat.min_eq_left (u' z).bound).symm)

theorem input (i : I) : Safe G (I := I) C (fun z _ => count (z.2 i).val) :=
  iterates (fun z _ => ⟨z.2 i,rfl,rfl⟩) (.input i)

theorem unit_good : Good G (I := I) C (fun _ _ => count 0) :=
  fun _ _ _ _ _ _ _ k => k

theorem count_bottom (n : Nat) : count n Powers.up none = none := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Powers.up ih

end Matching.Adversary.Probe

/-! A fresh endpoint isolates numerical input. A result attached to
an older endpoint must be saturated, since the iterator preserves the
fresh failure endpoint. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape count power)
open Trace (Base)
open Arena (Data Language Row)
variable {R I J D : Type} {G : Gates R} {a b : Ty} {n d : Nat} {Γ Δ : Ctx}

variable {v : Family R I C}

def Clear (v : Family R I C) := ∀ z t, ∃ i, v z t = count i

theorem read_cost (h : Safe G C v) (p : Clear v) :
    ∃ c, Cost G c ∧ ∀ z t, cap (v z t Powers.up (some 0)) = min (c z) 3 := by
  have k := ((h.app next).rename Nat.succ).app (endpoint 0)
  obtain ⟨j,c,a,q⟩ := k.good
  cases j with
  | zero =>
    refine ⟨c,a,fun z t => ?_⟩
    exact q z (Powers.front (some 0) t)
  | succ j =>
    refine ⟨fun _ => 3,.fixed 3,fun z t => ?_⟩
    have s : cap (v z t Powers.up none) = cap (offset (c z) (t j)) :=
      q z (Powers.front none t)
    apply (show cap (v z t Powers.up (some 0)) = cap (offset (c z) (t j))
      from q z (Powers.front (some 0) t)).trans
    obtain ⟨i,e⟩ := p z t
    rw [e,count_bottom] at s
    exact s.symm

theorem classify (h : Safe G C v) (p : Clear v) :
    (∀ z t, v z t = count 0) ∨ ∃ f, Circuit G f ∧ Delivers v f := by
  obtain ⟨c,a,q⟩ := read_cost h p
  rcases a with k|⟨u,⟨f,b,d⟩,k⟩
  · left
    intro z t
    obtain ⟨i,e⟩ := p z t
    have l := q z t
    rw [e,read_count,k,cap] at l
    rw [e,show i = 0 by omega]
  · refine Or.inr ⟨f,b,?_⟩
    intro z t
    obtain ⟨i,e⟩ := p z t
    have l := (q z t).trans (k z)
    rw [e,read_count,cap] at l
    have y := (u z).positive
    have m : 0 < i := by omega
    exact ⟨⟨i,m⟩,e,(Level.inj ((Level.truncate m).trans l)).trans (d z)⟩

theorem inspect (h : Safe G C v) :
    Silent G (fun z t => v z t id) ∨
    (∃ c : Point R I → Nat, (∀ z, 0 < c z) ∧ ∀ z t x,
      cap (v z t id x) = cap (offset (c z) x)) ∨
    (∀ z t, v z t = count 0) ∨ ∃ f, Circuit G f ∧ Delivers v f := by
  rcases unary (h.app identity) with k|⟨c,k,e⟩
  · exact Or.inl k
  right
  rcases k with l|⟨u,_,q⟩
  · right
    apply classify h
    intro z t
    have r (x) : cap (v z t id x) = cap x := by
      apply (e z t x).trans
      erw [l,Powers.offset_zero]
    exact iterator (h.localDef z t) (cap_small (r _) (by decide)) (cap_small (r _) (by decide))
  · refine Or.inl ⟨c,fun z => ?_,e⟩
    have a := (u z).positive
    have b := q z
    omega

end Matching.Adversary.Probe

/-! A box takes a fixed finite list of Church arguments. Extracting
all arguments at once gives equivalent tests under reindexing. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape count power)
open Trace (Base)
open Arena (Data Language Row)
variable {R I J D : Type} {G : Gates R} {a b : Ty} {n d : Nat} {Γ Δ : Ctx}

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

theorem safe_offer {h : Family R I (Box d)} (a : Safe G (Box d) h)
    (x : Fin d → Family R I C) (p : ∀ i, Safe G C (x i)) :
    Safe G C (fun z t => offer (h z t) (fun i => x i z t)) := by
  induction d with
  | zero => exact a
  | succ k ih =>
    have b : Safe G (C ⇒ Box k) h := a
    exact ih (b.app (p 0)) (fun i => x i.succ) (fun _ => p _)

theorem good_box {h : Family R I (Box d)}
    (p : ∀ (ρ : Nat → Nat) (x : Fin d → Family R I C), (∀ i, Safe G C (x i)) →
      Good G C (fun z t => offer (h z (t ∘ ρ)) (fun i => x i z t))) :
    Good G (Box d) h := by
  induction d with
  | zero => exact p id Fin.elim0 (fun i => i.elim0)
  | succ k ih =>
    intro ρ u l g
    apply ih
    intro τ x b
    have q : Safe G C u := ⟨l,g⟩
    let y := Fin.cases (motive := fun _ : Fin (k+1) => Family R I C) (fun z t => u z (t ∘ τ)) x
    have r (i) : Safe G C (y i) := by
      cases i using Fin.cases with
      | zero => exact q.rename τ
      | succ j => exact b j
    exact p (τ ∘ ρ) y r

def counts (x : I → Pos) : I → Model C := fun i => count (x i).val

def ValueAt (v : R → Model (Box d)) (r : R) (x : Fin d → Pos) := offer (v r) (counts x)

def Failed (v : R → Model (Box d)) := ∀ r x y, ValueAt v r x id y = none
def Zeroed (v : R → Model (Box d)) := ∀ r x, ValueAt v r x = count 0
def Positive (v : R → Model (Box d)) (f : Formula R (Fin d)) :=
  ∀ r x, ∃ y : Pos, ValueAt v r x = count y.val ∧ grade y = f r (grades x)

def View (G : Gates R) (v : R → Model (Box d)) :=
  Failed v ∨ Zeroed v ∨ ∃ f, Circuit G f ∧ Positive v f

theorem closed_offer {h : Model (Box d)} (p : closed (Box d) h) (x : Fin d → Pos) :
    closed C (offer h (counts x)) := by
  induction d with
  | zero => exact p
  | succ k ih =>
    have q : closed (C ⇒ Box k) h := p
    exact ih (realizes.app q (count_closed (x 0).val)) (fun i => x i.succ)

end Matching.Adversary.Probe

/-! The test uses three copies of the identity probe. A single
surrounding successor must already saturate the capped answer. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape count power)
open Trace (Base)
open Arena (Data Language Row)
variable {R I J D : Type} {G : Gates R} {a b : Ty} {n d : Nat} {Γ Δ : Ctx}

def clean (u : Model C) : Model C := fun f x => u id (u f x)
def pass (p u : Model C) : Model C := fun f x => p id (p (fun _ => u f x) x)
def test (p u : Model C) : Model C := fun f x => power (p id) 3 (p (fun _ => u f x) x)

def poison : Model C := fun _ _ => none

theorem clean_fail {u : Model C} (h : ∀ x, u id x = none) : clean u = poison :=
  funext fun _ => funext fun _ => h _

theorem clean_count (n) : clean (count n) = count n :=
  funext fun _ => funext fun _ => id_count n _

theorem pass_fail {p : Model C} (h : ∀ x, p id x = none) (u) : pass p u = poison :=
  funext fun _ => funext fun _ => h _

theorem pass_zero (u) : pass (count 0) u = count 0 := rfl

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

theorem test_good {p u : Family R I C} (h : Safe G C p)
    (body : ∀ f, Circuit G f → Delivers p f → Good G C u) :
    Good G C (fun z t => test (p z t) (u z t)) := by
  rcases inspect h with ⟨v,a,b⟩|⟨c,k,e⟩|l|⟨f,r,q⟩
  · intro ρ _ _ _ τ _ _ _
    apply (a.rename (τ ∘ ρ)).like
    intro z t
    exact b z (t ∘ τ ∘ ρ) _
  · intro ρ y _ _ τ x _ _
    apply Ground.like (u := fun _ _ => none) (bottom o)
    intro z t
    let s := t ∘ τ ∘ ρ
    apply (cap_iterate _ _ (e z s) 3 (p z s (fun _ => u z s (y z (t ∘ τ)) (x z t))
      (x z t))).trans
    erw [cap_offset]
    change _ = 3
    have a := k z
    omega
  · simp only [l,test_zero]
    exact unit_good
  · have a : (fun z t => test (p z t) (u z t)) = u := by
      funext z t
      obtain ⟨i,b,_⟩ := q z t
      rw [b,test_pos]
    rw [a]
    exact body f r q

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

/-! The raw operation sees only genuine positive numerals when its
result can affect an observation through this interface. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape count power)
open Trace (Base)
open Arena (Data Language Row)
variable {R I J D : Type} {G : Gates R} {a b : Ty} {n d : Nat} {Γ Δ : Ctx}

theorem marks_good (x : Fin d → Family R I C) (h : ∀ i, Safe G C (x i))
    (u : Family R I C)
    (body : (∀ i, ∃ f, Circuit G f ∧ Delivers (x i) f) → Good G C u) :
    Good G C (fun z t => marks (fun i => x i z t) (u z t)) := by
  induction d with
  | zero => exact body fun i => i.elim0
  | succ k ih =>
    apply test_good (h 0) (u := fun z t => marks (d := k) (fun i => x i.succ z t) (u z t))
    intro f a b
    apply ih (fun i => x i.succ) (fun _ => h _)
    intro q
    apply body
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨f,a,b⟩
    | succ j => exact q j

theorem collect_inputs (x : Fin d → Family R I C)
    (h : ∀ i, ∃ f, Circuit G f ∧ Delivers (x i) f) :
    ∃ v : Fin d → Formula R I, (∀ i, Circuit G (v i)) ∧
      ∀ z t, ∃ y : Fin d → Pos, (fun i => x i z t) = counts y ∧
        grades y = (fun i => v i z.1 (grades z.2)) := by
  refine ⟨fun i => Classical.choose (h i),fun i => (Classical.choose_spec (h i)).1,?_⟩
  intro z t
  have a i := (Classical.choose_spec (h i)).2 z t
  exact ⟨fun i => Classical.choose (a i),funext fun i => (Classical.choose_spec (a i)).1,
    funext fun i => (Classical.choose_spec (a i)).2⟩

theorem view_good {v : R → Model (Box d)} (p : View G v) :
    Good G (I := I) (Box d) (fun z _ => guardBox (v z.1)) := by
  apply good_box
  intro _ x h
  simp only [guardBox,offer_curry]
  apply marks_good x h
  intro q
  obtain ⟨w,k,a⟩ := collect_inputs x q
  let u : Family R I C := fun z t => clean (offer (v z.1) (fun i => x i z t))
  change Good G C u
  rcases p with l|l|⟨f,b,l⟩
  · have t : u = fun _ _ => poison := by
      funext z t
      obtain ⟨y,e,_⟩ := a z t
      unfold u
      rw [e]
      exact clean_fail (l z.1 y)
    rw [t]
    exact bottom C
  · have t : u = fun _ _ => count 0 := by
      funext z t
      obtain ⟨y,e,_⟩ := a z t
      unfold u
      rw [e,← ValueAt,l,clean_count]
    rw [t]
    exact unit_good
  · refine (iterates (v := u) ?_ (b.plug w k)).good
    intro z t
    obtain ⟨y,e,s⟩ := a z t
    obtain ⟨i,r,c⟩ := l z.1 y
    refine ⟨i,?_,c.trans (congrArg (f z.1) s)⟩
    unfold u
    rw [e,← ValueAt,r,clean_count]

end Matching.Adversary.Probe

/-! Structural induction over arbitrary pure code, with a separate
substitution argument for the pointwise definability requirement. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape count power)
open Trace (Base)
open Arena (Data Language Row)
variable {R I J D : Type} {G : Gates R} {a b : Ty} {n d : Nat} {Γ Δ : Ctx}

open Arena (Value Term)
variable {L : Language D} {H : Gates (Arena.Row D n)} {v : Value D n Γ a}

structure Basis (L : Language D) (G : Gates (Arena.Row D n)) : Prop where
  defines : ∀ {a} {u : Arena.Row D n → Model a}, L.atom a u → ∀ w, closed a (u w)
  uniform : ∀ {a I} {u : Arena.Row D n → Model a}, L.atom a u →
    Good G (I := I) a (fun z _ => u z.1)

theorem pointwise (p : Basis L H) (h : Data L a v) (w : Arena.Row D n) :
    ∃ t : Tm Γ a, ∀ e, eval dark e t = v w e := by
  induction h with
  | var i => exact ⟨.var i,fun _ => rfl⟩
  | con a => exact ⟨.con 0,fun _ => rfl⟩
  | atom k =>
    obtain ⟨t,q⟩ := p.defines k w
    refine ⟨sub empty t,fun e => ?_⟩
    rw [eval_sub]
    apply Eq.trans _ q
    congr 1
    funext _ i
    cases i
  | app _ _ f g =>
    obtain ⟨t,s⟩ := f
    obtain ⟨u,r⟩ := g
    exact ⟨.app t u,fun e => congr (s e) (r e)⟩
  | lam _ k =>
    obtain ⟨t,s⟩ := k
    exact ⟨.lam t,fun _ => funext fun _ => s _⟩

theorem intrinsic (p : Basis L H) (h : Data L a v) (w : Arena.Row D n) (e : Assignment Counts Γ)
    (k : ∀ {b} (i : Var Γ b), regular b (e i)) : regular a (v w e) := by
  obtain ⟨t,q⟩ := pointwise p h w
  let σ : Sub Γ [o,U] := fun i => Classical.choose (k i)
  refine ⟨sub σ t,?_⟩
  rw [eval_sub,← q]
  congr 1
  funext _ i
  exact Classical.choose_spec (k i)

theorem safe_data (p : Basis L H) (h : Data L a v)
    (e : Point (Arena.Row D n) I → Tape → Assignment Counts Γ)
    (k : ∀ {b} (i : Var Γ b), Safe H b (fun z t => e z t i)) :
    Safe H a (fun z t => v z.1 (e z t)) := by
  induction h with
  | var i => exact k i
  | con a => exact ⟨fun _ _ => ⟨.con 0,rfl⟩,bottom _⟩
  | atom q => exact ⟨fun _ _ => closed_regular (p.defines q _),p.uniform q⟩
  | app _ _ f g => exact (f e k).app (g e k)
  | @lam Γ a b u r ih =>
    refine ⟨fun z t => intrinsic p (Data.lam r) z.1 _ (fun i => (k i).localDef z t),?_⟩
    intro ρ x b g
    refine (ih (fun z t => extend (a := a) (x z t) (e z (t ∘ ρ))) ?_).good
    intro _ i
    cases i with
    | vz => exact ⟨b,g⟩
    | vs i => exact (k i).rename ρ

theorem term_closed (p : Basis L H) {u : Arena.Row D n → Model a} (q : Term L a u) (w : Arena.Row D n) :
    closed a (u w) := by
  obtain ⟨t,k⟩ := pointwise p q w
  exact ⟨t,k nil⟩

theorem safe_term (p : Basis L H) {u : Arena.Row D n → Model a} (q : Term L a u) :
    Safe H (I := I) a (fun z _ => u z.1) :=
  safe_data p q (fun _ _ => nil) (fun i => nomatch i)

end Matching.Adversary.Probe

/-! A derived term with any fixed number of Church inputs has one
uniform class over all rows and all tuples of positive numerals. -/
namespace Matching.Adversary.Probe

open Trim
open Powers (Model dark Counts nil offset Tape count power)
open Trace (Base)
open Arena (Data Language Row)
variable {R I J D : Type} {G : Gates R} {a b : Ty} {n d : Nat} {Γ Δ : Ctx}

theorem view_of_safe {v : R → Model (Box d)}
    (c : ∀ r, closed (Box d) (v r))
    (s : Safe G (I := Fin d) (Box d) (fun z _ => v z.1)) : View G v := by
  let u : Family R (Fin d) C := fun z _ => ValueAt v z.1 z.2
  have h : Safe G C u := safe_offer s (fun i z _ => count (z.2 i).val) input
  have a (r x) := closed_shape (closed_offer (c r) x)
  obtain ⟨j,k,p,f⟩ := ((h.app identity).app (endpoint 0)).good
  have b (r x) : cap (ValueAt v r x id (some 0)) = min (k (r,x)) 3 :=
    f (r,x) (fun _ => some 0)
  rcases p with m|⟨w,_,m⟩
  · right
    have t : Clear u := by
      intro z _
      rcases a z.1 z.2 with l|l
      · have e := b z.1 z.2
        unfold ValueAt at e
        erw [l,m] at e
        cases e
      · exact l
    rcases classify h t with q|⟨g,i,q⟩
    · exact Or.inl (fun r x => q (r,x) (fun _ => none))
    · exact Or.inr ⟨g,i,fun r x => q (r,x) (fun _ => none)⟩
  · left
    intro r x
    rcases a r x with l|⟨i,l⟩
    · exact l
    · have e := (b r x).trans (m (r,x))
      unfold ValueAt at e
      erw [l,id_count] at e
      have q := (w (r,x)).positive
      exact (Nat.ne_of_gt q e.symm).elim

theorem term_view {L : Language D} {H : Gates (Arena.Row D n)}
    (p : Basis L H) {v : Arena.Row D n → Model (Box d)} (q : Arena.Term L (Box d) v) :
    View H v := view_of_safe (term_closed p q) (safe_term p q)

end Matching.Adversary.Probe
