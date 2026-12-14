import AdvDirectWorld
import AdvSyntaxWalk

/-! # Calling a register or a child in its own fresh inputs

The checks on the all-ones vector are made in the caller's world.
The positive branch can then inspect a *single* circuit with new
independent variables for every argument. For a child, first add two
register slots and only then add the new numerical variable. -/

namespace Matching.Adversary.Direct

open Probe Arena Arena.Paths Arena.Code
open Probe.Level (one two big)
open Powers (Model count offset Tape Counts dark black)
open Trim (o U C A)
open Trace (Base)
variable {I J K : Type} {d n m l : Nat} {a b : Ty} {Γ : Ctx}
variable {B : Board (Fin d)}

variable {k : Nat}

theorem safe_offer {v : Values d n I (Box k)} (h : Safe B (Box k) v)
    {x : Fin k → Values d n I C} (p : ∀ i, Safe B C (x i)) :
    Safe B C (fun z t => offer (v z t) (fun i => x i z t)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have b : Safe B (C ⇒ Box k) v := h
    exact ih (b.app (p 0)) (x := fun i => x i.succ) (fun _ => p _)

theorem good_box {v : Values d n I (Box k)}
    (p : ∀ {m J} (f : Change n I m J) (x : Fin k → Values d m J C),
      (∀ i, Safe B C (x i)) → Tested B (fun z t => offer (along v f z t) (fun i => x i z t))) :
    Good B (Box k) v := by
  induction k generalizing n I with
  | zero => exact goodC (fun f => @p _ _ f Fin.elim0 (fun i => i.elim0))
  | succ k ih =>
    intro m J f u a b
    apply ih
    intro l K g x h
    let y := Fin.cases (motive := fun _ : Fin (k+1) => Values d l K C) (along u g) x
    have r (i) : Safe B C (y i) := by
      cases i using Fin.cases with
      | zero => exact (Safe.mk a b).change g
      | succ j => exact h j
    have c : Tested B _ := p (f.thenDo g) y r
    rw [← compose] at c
    exact @c

theorem marks_tested (x : Fin k → Values d n I C) (h : ∀ i, Safe B C (x i))
    (u : Values d n I C) (body : (∀ i, Numeric B (x i)) → Tested B u) :
    Tested B (fun z t => marks (fun i => x i z t) (u z t)) := by
  induction k with
  | zero => exact @body (fun i => i.elim0)
  | succ k ih =>
    apply checked (h 0) (u := fun z t => marks (d := k) (fun i => x i.succ z t) (u z t))
    intro p
    apply ih (fun i => x i.succ) (fun _ => h _)
    intro q
    apply body
    intro i
    cases i using Fin.cases with
    | zero => exact p
    | succ j => exact q j

theorem numeric_vector {x : Fin k → Values d n I C} (h : ∀ i, Numeric B (x i)) :
    ∃ v : Fin k → Expr d n I, (∀ i, Tracked B (v i)) ∧
      ∀ z t, ∃ y : Fin k → Pos, (fun i => x i z t) = counts y ∧
        grades y = (fun i => v i z.1 (grades z.2)) := by
  refine ⟨fun i => Classical.choose (h i),fun i => (Classical.choose_spec (h i)).1,?_⟩
  intro z t
  have a i := (Classical.choose_spec (h i)).2 z t
  exact ⟨fun i => Classical.choose (a i),funext fun i => (Classical.choose_spec (a i)).1,
    funext fun i => (Classical.choose_spec (a i)).2⟩

theorem tracked_plug {v : Expr d n J} (h : FormulaOk B v) {w : J → Expr d n I}
    (k : ∀ i, Tracked B (w i)) : Tracked B (fun r x => v r (fun i => w i r x)) :=
  ⟨_,h.plug (w := fun i => Classical.choose (k i)) (fun i => (Classical.choose_spec (k i)).1),
    fun r x => (h.poly r).map (fun i => (Classical.choose_spec (k i)).2 r x)⟩

def supplyAt (i : Name n) : Values d n I (Box d) :=
  fun z _ => token z.1.mode (z.1.slots i)

theorem safe_token (i : Name n) : Safe (I := I) B (Box d) (supplyAt i) := by
  refine ⟨fun _ _ => closed_regular (token_closed _ _),good_box ?_⟩
  intro m J f x h
  let j := point f.slots i
  let u : Values d m J C := fun z t => clean
    (offer (tokenBody z.1.mode (z.1.slots j)) (fun i => x i z t))
  have e : (fun z t => offer (along (supplyAt i) f z t) (fun i => x i z t)) =
      (fun z t => marks (fun i => x i z t) (u z t)) := by
    funext z t
    exact offer_curry _ _
  rw [e]
  apply marks_tested x h
  intro b
  obtain ⟨w,k,a⟩ := numeric_vector b
  apply powers (tracked_plug (literal_ok B j) k)
  intro z t
  obtain ⟨y,l,s⟩ := a z t
  obtain ⟨i,q,r⟩ := body_reads z.1.mode (z.1.slots j) y
  refine ⟨i,?_,r.trans (congrArg (literal j z.1) s)⟩
  unfold u
  rw [l,q,clean_count]

def newNumbers (n : Nat) (I J : Type) : Change n I n (I ⊕ J) :=
  ⟨idIndex n,Sum.inl,id⟩

theorem old_values (v : Values d n I a) (r : TestRow d n) (y : I → Pos)
    (x : J → Pos) (t : Tape) : along v (newNumbers n I J) (r,extendBy y x) t = v (r,y) t := by
  simp only [along,newNumbers,restrict,pull_id,Function.comp_id]
  rfl

theorem joined_grades (x : I → Pos) (y : J → Pos) :
    grades (extendBy x y) = extendBy (grades x) (grades y) := by
  funext i
  cases i <;> rfl

theorem Numeric.at_point {p : Values d n I C} (h : Numeric B p) (z : Place d n I) (t : Tape) :
    ∃ i : Pos, p z t = count i.val := by
  obtain ⟨_,_,f⟩ := h
  obtain ⟨i,e,_⟩ := f z t
  exact ⟨i,e⟩

theorem Numeric.separate {p : Values d n (I ⊕ J) C} (h : Numeric B p) :
    ∃ f, Tracked B f ∧ ∀ (z : Place d n I) t (x : J → Pos),
      Means (f z.1 (extendBy (grades z.2) (grades x))) (p (z.1,extendBy z.2 x) t) := by
  obtain ⟨f,k,q⟩ := h
  refine ⟨f,k,fun z t x => ?_⟩
  rw [← joined_grades]
  exact q (z.1,extendBy z.2 x) t

theorem sample_safe {s : Values d n I (Box d)} (h : Safe B (Box d) s) :
    Safe B C (fun z t => sample (s z t)) :=
  safe_offer h (x := fun _ _ _ => count 1) (fun _ => positive (number one))

theorem register {s : Values d n I (Box d)} (h : Safe B (Box d) s)
    (e : Numeric B (fun z t => sample (s z t))) :
    ∃ f : Regs d n I, Tracked B f ∧ ∀ z t, Reads (atEnv (f z.1) (grades z.2)) (s z t) := by
  let p : Values d n (I ⊕ Fin d) C := fun z t =>
    offer (along s (newNumbers n I (Fin d)) z t) (fun i => count (z.2 (.inr i)).val)
  have a : Safe B C p := safe_offer (h.change (newNumbers n I (Fin d)))
    (x := fun i z _ => count (z.2 (.inr i)).val) (fun i => input (Sum.inr i))
  have b (z : Place d n I) t (x : Fin d → Pos) :
      p (z.1,extendBy z.2 x) t = offer (s z t) (counts x) := by
    unfold p
    rw [old_values]
    rfl
  let z : Place d n I := (hi B,fun _ => number one)
  let t : Tape := fun _ => none
  obtain ⟨i,r⟩ := e.at_point z t
  have q := from_sample a (i := i) ((b z t (fun _ => number one)).trans r)
  obtain ⟨f,l,w⟩ := q.separate
  exact ⟨f,l,fun z t x => b z t x ▸ w z t x⟩

theorem output {v : Values d n I A} (h : Safe B A v)
    {z : Place d n I} {t : Tape} {i j : Pos} (e : v z t (count i.val) = count j.val) :
    ∃ f : Expr d n (I ⊕ Unit), Tracked B f ∧
      ∀ z t, Acts (unroll (f z.1) (grades z.2)) (v z t) := by
  let p : Values d n (I ⊕ Unit) C := fun z t =>
    along v (newNumbers n I Unit) z t (count (z.2 (.inr ())).val)
  have a : Safe B C p := (h.change (newNumbers n I Unit)).app (input (Sum.inr ()))
  have b (z : Place d n I) t (x : Pos) :
      p (z.1,extendBy z.2 (fun _ => x)) t = v z t (count x.val) := by
    unfold p
    rw [old_values]
    rfl
  obtain ⟨f,l,w⟩ := (from_sample a (i := j) ((b z t i).trans e)).separate
  exact ⟨f,l,fun z t x => b z t x ▸ w z t (fun _ => x)⟩

abbrev Branch (d : Nat) := Box d ⇒ Box d ⇒ A

def call (m : Mode (Fin d)) (h : Model (Branch d)) : Replies d :=
  fun i => h (token m i.1) (token m i.2)

def tryChild (m : Mode (Fin d)) (g : Fin d) (h : Model (Branch d)) :=
  call m h (g,g) (count 1)

def sampleChild (h : Values d n I (Branch d)) : Values d n I C :=
  fun z t => tryChild z.1.mode (z.1.slots none) (h z t)

theorem child_safe {h : Values d n I (Branch d)} (k : Safe B (Branch d) h) :
    Safe B C (sampleChild h) :=
  ((k.app (safe_token none)).app (safe_token none)).app (positive (number one))

theorem child {h : Values d n I (Branch d)} (k : Safe B (Branch d) h)
    (p : Numeric B (sampleChild h)) :
    ∃ f : ChildMap d n I, Tracked B f ∧ ∀ z t i,
      Acts (unroll (f (more z.1 i)) (grades z.2)) (call z.1.mode (h z t) i) := by
  let a : Change n I (n+2) I := ⟨olderIndex n,id,id⟩
  let v : Values d (n+2) I A := fun z t =>
    along h a z t (supplyAt (some 0) z t) (supplyAt (some 1) z t)
  have l : Safe B A v :=
    ((k.change a).app (safe_token (some 0))).app (safe_token (some 1))
  have b (z : Place d n I) (t : Tape) (i : Fin d × Fin d) :
      v (more z.1 i,z.2) t = call z.1.mode (h z t) i := by
    simp only [v,a,along,restrict,forget_pair,Function.comp_id]
    rfl
  let z : Place d n I := (hi B,fun _ => number one)
  let t : Tape := fun _ => none
  obtain ⟨i,e⟩ := p.at_point z t
  have r := (congrFun (b z t (z.1.slots none,z.1.slots none)) (count 1)).trans e
  obtain ⟨f,q,w⟩ := output l (i := number one) (j := i) r
  exact ⟨f,q,fun z t i => b z t i ▸ w (more z.1 i,z.2) t⟩

end Matching.Adversary.Direct
