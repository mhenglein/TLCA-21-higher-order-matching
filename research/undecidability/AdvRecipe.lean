import AdvGateForce

/-! # Building the finite tables for a controller -/

/-! First-order arithmetic expressions for the body of each supplied
operation. The same expressions will run on levels, counters and syntax. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

structure Algebra (D X : Type) where
  unit : X
  double : X
  mul : X → X → X
  left : (D → X) → X
  right : (D → X) → X
  child : D × D → X → X

inductive Recipe (D : Type) where
  | seed
  | unit
  | double
  | mul (p q : Recipe D)
  | left (f : D → Recipe D)
  | right (f : D → Recipe D)
  | child (i : D × D) (p : Recipe D)

def use (a : Algebra D X) (x : X) : Recipe D → X
  | .seed => x
  | .unit => a.unit
  | .double => a.double
  | .mul p q => a.mul (use a x p) (use a x q)
  | .left f => a.left (fun i => use a x (f i))
  | .right f => a.right (fun i => use a x (f i))
  | .child i p => a.child i (use a x p)

structure Related (r : X → Y → Prop) (a : Algebra D X) (b : Algebra D Y) : Prop where
  unit : r a.unit b.unit
  double : r a.double b.double
  mul : ∀ {x y u v}, r x u → r y v → r (a.mul x y) (b.mul u v)
  left : ∀ {x y}, (∀ i, r (x i) (y i)) → r (a.left x) (b.left y)
  right : ∀ {x y}, (∀ i, r (x i) (y i)) → r (a.right x) (b.right y)
  child : ∀ i {x y}, r x y → r (a.child i x) (b.child i y)

theorem Related.use {r : X → Y → Prop} {a : Algebra D X} {b : Algebra D Y}
    (h : Related r a b) {x y} (k : r x y) (p : Recipe D) :
    r (use a x p) (use b y p) := by
  induction p with
  | seed => exact k
  | unit => exact h.unit
  | double => exact h.double
  | mul _ _ l t => exact h.mul l t
  | left _ l => exact h.left l
  | right _ l => exact h.right l
  | child i _ t => exact h.child i t

def chain (x : Recipe D) : List (D × D) → Recipe D
  | [] => x
  | i :: l => .child i (chain x l)

def all : List (D × D) → Recipe D
  | [] => .unit
  | i :: l => .mul (.child i .seed) (all l)

def cell : Option (Bool → D × D) → Recipe D
  | none => .unit
  | some f => .child (f true) (.child (f false) .seed)

variable [DecidableEq D]

def outside (f : (D → Recipe D) → Recipe D) (c : D) :=
  f (fun i => if i = c then .unit else .double)

def both (f : (D → Recipe D) → Recipe D) (c : D) :=
  f (fun i => if i = c then outside f c else .unit)

def finish (B : Board D) : Mode D → Recipe D
  | .high | .low => .seed
  | .kill => .unit
  | .mix => .left (fun _ => .seed)
  | .same c => .mul .seed (outside .left c)
  | .group c => .mul .seed (both .left c)
  | .game i => .left (fun j => if (B.game i).accept j then .seed else .unit)

def visit (B : Board D) (P : Palette D) (a : Act) : Mode D → Recipe D
  | .high | .low | .kill => .child (B.ghost,B.ghost) .seed
  | .mix => .left (fun _ => .right (fun _ => chain .seed P.pairs))
  | .same c =>
      .mul (.mul .seed (.mul (outside .left c) (outside .right c))) (.child (c,c) .seed)
  | .group c =>
      .mul (.mul .seed (.mul (both .left c) (both .right c))) (all P.pairs)
  | .game b => .left (fun i => .right (fun j => cell ((B.game b).next a i j)))

end Matching.Adversary.Arena.Code

/-! The expressions reduce to exactly the wire tests in the comparison proof. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

def levels (s t : Port D) (w : Children D) : Algebra D Level :=
  ⟨one,two,Level.mul,s,t,w⟩

variable {s t : Port D} {w : Children D} {x : Level}

theorem use_chain (l : List (D × D)) :
    use (levels s t w) x (chain .seed l) = sequence w l x := by
  induction l with
  | nil => rfl
  | cons i _ h => exact congrArg (w i) h

theorem use_all (l : List (D × D)) :
    use (levels s t w) x (all l) = product w l x := by
  induction l with
  | nil => rfl
  | cons i _ h => exact congrArg ((w i x).mul) h

theorem use_cell (f : Option (Bool → D × D)) :
    use (levels s t w) x (cell f) = entry w f x := by
  cases f <;> rfl

variable [DecidableEq D] {B : Board D} {P : Palette D}

def Call (z : Algebra D Level) (x : Level)
    (f : (D → Recipe D) → Recipe D) (g : Port D) :=
  ∀ a, use z x (f a) = g (fun i => use z x (a i))

omit [DecidableEq D] in
theorem left : Call (levels s t w) x .left s := fun _ => rfl
omit [DecidableEq D] in
theorem right : Call (levels s t w) x .right t := fun _ => rfl

theorem outside_eq {f g} (h : Call (levels s t w) x f g) (c) :
    use (levels s t w) x (outside f c) = other c g two := by
  rw [outside,h]
  apply congrArg g
  funext i
  unfold rest
  by_cases e : i = c
  · rw [if_pos e,if_pos e]; rfl
  · rw [if_neg e,if_neg e]; rfl

theorem both_eq {f g} (h : Call (levels s t w) x f g) (c) :
    use (levels s t w) x (both f c) = paired c g := by
  rw [both,h]
  apply congrArg g
  funext i
  unfold only
  by_cases e : i = c
  · rw [if_pos e,if_pos e]; exact outside_eq h c
  · rw [if_neg e,if_neg e]; rfl

theorem finish_eq (B : Board D) (m : Mode D) :
    use (levels s t w) x (finish B m) = stopAt B m s x := by
  cases m with
  | high | low | kill | mix => rfl
  | same c => exact congrArg (x.mul) (outside_eq left c)
  | group c => exact congrArg (x.mul) (both_eq left c)
  | game b =>
    apply congrArg s
    funext i
    dsimp only
    cases (B.game b).accept i <;> rfl

theorem visit_eq (B : Board D) (P : Palette D) (a) (m : Mode D) :
    use (levels s t w) x (visit B P a m) = stepAt B P a m s t w x := by
  cases m with
  | high | low | kill => rfl
  | mix =>
    apply congrArg s
    funext _
    apply congrArg t
    funext _
    exact use_chain _
  | same c =>
    exact congrArg (fun z => (x.mul z).mul (w (c,c) x))
      (congr (congrArg Level.mul (outside_eq left c)) (outside_eq right c))
  | group c =>
    exact congr (congrArg Level.mul (congrArg (x.mul)
      (congr (congrArg Level.mul (both_eq left c)) (both_eq right c)))) (use_all _)
  | game b =>
    apply congrArg s
    funext _
    apply congrArg t
    funext _
    exact use_cell _

end Matching.Adversary.Arena.Code

/-! A level records exactly a capped positive numeral. The relation
is stable under evaluation of every recipe. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

def mult (p q : Model C) : Model C := fun f => p (q f)

theorem count_mult (i j : Nat) : mult (count i) (count j) = count (i*j) := by
  funext f x
  induction i with
  | zero => rw [Nat.zero_mul]; rfl
  | succ i h =>
    change Powers.power f j (mult (count i) (count j) f x) = _
    rw [h,Nat.succ_mul,Nat.add_comm (i*j)]
    exact power_sum f _ _ _

def Means (x : Level) (v : Model C) := ∃ i : Pos, v = count i.val ∧ grade i = x

def Acts (f : Wire) (v : Model A) := ∀ i : Pos, Means (f (grade i)) (v (count i.val))

def Reads (s : Port (Fin d)) (v : Model (Box d)) :=
  ∀ x : Fin d → Pos, Means (s (grades x)) (offer v (counts x))

theorem Means.id (i : Pos) : Means (grade i) (count i.val) := ⟨i,rfl,rfl⟩
theorem Means.unit : Means one (count 1) := Means.id (number one)
theorem Means.double : Means two (count 2) := Means.id (number two)

theorem Means.mul {x y v w} (h : Means x v) (k : Means y w) :
    Means (x.mul y) (mult v w) := by
  obtain ⟨i,rfl,rfl⟩ := h
  obtain ⟨j,rfl,rfl⟩ := k
  let m : Pos := ⟨i.val*j.val,Nat.mul_pos i.property j.property⟩
  refine ⟨m,count_mult i.val j.val,Level.inj ?_⟩
  rw [grade_num,Level.mul_num]
  exact min_mul ((grade_num i).symm.trans (Nat.min_eq_left (grade i).bound).symm)
    ((grade_num j).symm.trans (Nat.min_eq_left (grade j).bound).symm)

theorem Means.small {x v} (h : Means x v) (k : x.num < 3) : v = count x.num := by
  obtain ⟨i,rfl,rfl⟩ := h
  have a := grade_num i
  exact congrArg count (show i.val = _ by omega)

theorem Acts.map {f v} (h : Acts f v) {x y} (k : Means x y) : Means (f x) (v y) := by
  obtain ⟨i,rfl,rfl⟩ := k
  exact h _

theorem Reads.map {s : Port (Fin d)} {v} (h : Reads s v) {x y}
    (k : ∀ i, Means (x i) (y i)) : Means (s x) (offer v y) := by
  let w := fun i => Classical.choose (k i)
  have a : y = counts w := funext fun i => (Classical.choose_spec (k i)).1
  have b : grades w = x := funext fun i => (Classical.choose_spec (k i)).2
  rw [a,← b]
  exact h _

def arithmetic (s t : Model (Box d)) (u : Fin d × Fin d → Model A) :
    Algebra (Fin d) (Model C) :=
  ⟨count 1,count 2,mult,offer s,offer t,u⟩

theorem means_use {s t : Port (Fin d)} {w : Children (Fin d)}
    {u v : Model (Box d)} {y : Fin d × Fin d → Model A}
    (a : Reads s u) (b : Reads t v) (c : ∀ i, Acts (w i) (y i)) (x : Pos) (p : Recipe (Fin d)) :
    Means (use (levels s t w) (grade x) p) (use (arithmetic u v y) (count x.val) p) := by
  have h : Related Means (levels s t w) (arithmetic u v y) :=
    ⟨Means.unit,Means.double,Means.mul,a.map,b.map,fun i => (c i).map⟩
  exact h.use (Means.id x) p

end Matching.Adversary.Arena.Code

/-! A register represents a subset of the palette. Feed in one
argument per colour and multiply the selected entries. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

def fold (mul : X → X → X) (unit : X) (w : D → X) : List D → X
  | [] => unit
  | i :: l => mul (w i) (fold mul unit w l)

theorem fold_related {r : X → Y → Prop} {a : X → X → X} {b : Y → Y → Y}
    {e : X} {f : Y} {u : D → X} {v : D → Y}
    (h : r e f) (j : ∀ {x y z t}, r x z → r y t → r (a x y) (b z t))
    (k : ∀ i, r (u i) (v i)) (l) : r (fold a e u l) (fold b f v l) := by
  induction l with
  | nil => exact h
  | cons i _ ih => exact j (k i) ih

abbrev State (d : Nat) := Model (Box d)
abbrev Replies (d : Nat) := Fin d × Fin d → Model A

def select (m : Mode (Fin d)) (i : Fin d) (unit : X) (x : Fin d → X) :=
  fun j => if bit m i j then x j else unit

def port (m : Mode (Fin d)) (i : Fin d) : Port (Fin d) :=
  fun x => fold Level.mul one (select m i one x) (List.finRange d)

def tokenBody (m : Mode (Fin d)) (i : Fin d) : State d :=
  Probe.curry d (fun x => fold mult (count 1) (select m i (count 1) x) (List.finRange d))

def token (m : Mode (Fin d)) (i : Fin d) : State d := guardBox (tokenBody m i)

theorem body_reads (m : Mode (Fin d)) (i : Fin d) :
    Reads (port m i) (tokenBody m i) := by
  intro x
  rw [tokenBody,offer_curry,port]
  apply fold_related Means.unit Means.mul
  intro j
  unfold select
  split
  · exact Means.id _
  · exact Means.unit

theorem token_reads (m : Mode (Fin d)) (i : Fin d) :
    Reads (port m i) (token m i) := by
  intro x
  obtain ⟨j,q,s⟩ := body_reads m i x
  rw [token,offer_guard,q,clean_count]
  exact ⟨j,rfl,s⟩

def literal (i : Name n) : Ports (Fin d) n := fun r => port r.mode (r.slots i)

theorem mask_circuit (B : Board (Fin d)) (i : Name n) :
    Circuit (Gate B) (literal i) := by
  have p (l : List (Fin d)) : Circuit (Gate (n := n) B)
      (fun r x => fold Level.mul one (select r.mode (r.slots i) one x) l) := by
    induction l with
    | nil => exact .fixed one
    | cons j _ ih =>
      have a : (fun (r : Row (Fin d) n) (x : Fin d → Level) =>
        select r.mode (r.slots i) one x j) = fun r x => mask i j r (x j) := by
        funext r x
        unfold select mask pick
        split <;> rfl
      have b := Circuit.apply (gate_mask B i j) (Circuit.input (I := Fin d) j)
      rw [← a] at b
      exact b.mul ih
  exact p _

theorem token_view (B : Board (Fin d)) (i : Name n) :
    View (Gate B) (fun r => tokenBody r.mode (r.slots i)) :=
  Or.inr (Or.inr ⟨_,mask_circuit B i,fun _ => body_reads _ _⟩)

end Matching.Adversary.Arena.Code

/-! The literal register passes all local checks. On singleton
rows it returns the entry named by the slot colour. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}

theorem fold_one {f : D → Level} {l : List D} (p : ∀ i ∈ l, f i = one) :
    fold Level.mul one f l = one := by
  induction l with
  | nil => rfl
  | cons _ _ h =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp p
    exact (mul_cold _ _).mpr ⟨a,h b⟩

theorem fold_at {f : D → Level} {l : List D} {j : D} (k : j ∈ l) (h : l.Nodup)
    (p : ∀ i ∈ l, i ≠ j → f i = one) : fold Level.mul one f l = f j := by
  induction l with
  | nil => cases k
  | cons i l ih =>
    obtain ⟨z,b⟩ := List.nodup_cons.mp h
    obtain ⟨x,y⟩ := List.forall_mem_cons.mp p
    rw [fold]
    rcases List.mem_cons.mp k with rfl|a
    · rw [fold_one (fun t s => y t s (by rintro rfl; exact z s))]
      cases f j <;> rfl
    · rw [x (by rintro rfl; exact z a),ih a b y]
      cases f j <;> rfl

theorem singleton_port {m : Mode (Fin d)} (h : Single m) (i : Fin d) (x) :
    port m i x = x i := by
  apply (fold_at (List.mem_finRange i) (List.nodup_finRange _) ?_).trans
  · rw [select,if_pos ((single_bit h _ _).mpr rfl)]
  · exact fun j _ k => if_neg (fun a => k ((single_bit h _ _).mp a))

theorem same_port (c : Fin d) : other c (port (.same c) c) two = one := by
  apply fold_one
  intro i _
  by_cases h : i = c
  · simp [select,bit,rest,h,off]
  · simp [select,bit,h]

theorem group_port (c i : Fin d) : paired c (port (.group c) i) = one := by
  by_cases e : i = c
  · subst i
    have k : other c (port (.group c) c) two = one := by
      apply fold_one
      intro i _
      by_cases h : i = c
      · simp [select,bit,rest,h,off]
      · simp [select,bit,h]
    unfold paired
    rw [k]
    apply fold_one
    intro i _
    unfold select only
    split
    · dsimp only
      split <;> rfl
    · rfl
  · apply fold_one
    intro j _
    by_cases h : j = c
    · simp [select,bit,h,e]
    · simp [select,bit,h,e,only,off]

end Matching.Adversary.Arena.Code

/-! Before committing to a branch, check the common numerical class
of each supplied argument. A single sample suffices even for the child,
whose class is uniform over the enlarged set of rows. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {a : Act}
  {s t : State d} {u : Replies d} {v : Port (Fin d)} {w : Children (Fin d)}

def sample (s : State d) := offer s (fun _ => count 1)
def watch (y : Model C) (f : Model A) : Model A := fun x => pass y (f x)

def stopRaw (B : Board (Fin d)) (m : Mode (Fin d)) (s : State d) : Model A :=
  watch (sample s) (fun x => use (arithmetic s s (fun _ => id)) x (finish B m))

def stepRaw (B : Board (Fin d)) (P : Palette (Fin d)) (a : Act)
    (m : Mode (Fin d)) (s t : State d) (u : Replies d) : Model A :=
  watch (sample s) (watch (sample t) (watch (u (B.ghost,B.ghost) (count 1))
    (fun x => use (arithmetic s t u) x (visit B P a m))))

def answer (f : Model A) : Model A := guardBox (d := 1) f

def done (B : Board (Fin d)) (m : Mode (Fin d)) (_g : Fin d) (s : State d) :=
  answer (stopRaw B m s)

def join (B : Board (Fin d)) (P : Palette (Fin d)) (m : Mode (Fin d)) (_g : Fin d)
    (a : Act) (s t : State d) (u : Replies d) := answer (stepRaw B P a m s t u)

theorem watch_ok {y} (h : ∃ i : Pos, y = count i.val) (f) : watch y f = f := by
  obtain ⟨i,rfl⟩ := h
  exact funext fun _ => pass_pos _ _

theorem sample_ok (p : Reads v s) : ∃ i : Pos, sample s = count i.val := by
  obtain ⟨i,h,_⟩ := p (fun _ => number one)
  exact ⟨i,h⟩

theorem child_ok (p : ∀ i, Acts (w i) (u i)) (i) :
    ∃ j : Pos, u i (count 1) = count j.val := by
  obtain ⟨j,h,_⟩ := p i (number one)
  exact ⟨j,h⟩

theorem answer_acts {f g} (h : Acts f g) : Acts f (answer g) := by
  intro i
  obtain ⟨j,k,l⟩ := h i
  have t : answer g (count i.val) = clean (g (count i.val)) :=
    offer_guard (d := 1) g (fun _ => i)
  rw [t,k,clean_count]
  exact ⟨j,rfl,l⟩

theorem stop_acts (p : Reads v s) (B : Board (Fin d)) (m : Mode (Fin d)) :
    Acts (stopAt B m v) (stopRaw B m s) := by
  unfold stopRaw
  erw [watch_ok (sample_ok p)]
  intro i
  have h := means_use p p (w := fun _ => id) (y := fun _ => id)
    (fun _ x => Means.id x) i (finish B m)
  rw [finish_eq] at h
  exact h

theorem step_acts {z} (p : Reads v s) (q : Reads z t) (h : ∀ i, Acts (w i) (u i))
    (B : Board (Fin d)) (P : Palette (Fin d)) (a) (m) :
    Acts (stepAt B P a m v z w) (stepRaw B P a m s t u) := by
  unfold stepRaw
  erw [watch_ok (sample_ok p),watch_ok (sample_ok q),watch_ok (child_ok h _)]
  intro i
  have k := means_use p q h i (visit B P a m)
  rw [visit_eq] at k
  exact k

end Matching.Adversary.Arena.Code

/-! Uniform failure and zero cases do not depend on which child
is later inspected. In the positive case use the gate proof. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
abbrev Terms (d n : Nat) := Row (Fin d) n → State d
abbrev Results (d n : Nat) := Row (Fin d) n → Model A

variable {B : Board (Fin d)} {P : Palette (Fin d)} {a : Act}
  {s t : Terms d n} {u : Results d (n+2)} {v : Results d n}

def Response (B : Board (Fin d)) (v : Results d n) := View (d := 1) (Gate B) v

theorem response_of_gate {f : Wires (Fin d) n} (p : Gate B f)
    (h : ∀ r, Acts (f r) (v r)) : Response B v :=
  Or.inr (Or.inr ⟨_,Circuit.apply p (.input (0 : Fin 1)),fun r x => h r (x 0)⟩)

theorem extract_gate {f : Formula (Row (Fin d) n) (Fin 1)}
    (p : Circuit (Gate B) f) (h : Positive (d := 1) v f) :
    ∃ w, Gate B w ∧ ∀ r, Acts (w r) (v r) :=
  ⟨_,diag_gate p,fun r i => h r (fun _ => i)⟩

theorem watch_fail {x : Row (Fin d) n → Model C} (h : ∀ r y, x r id y = none) :
    Response B (fun r => watch (x r) (v r)) := by
  left
  intro r i y
  exact h _ _

theorem watch_zero {x : Row (Fin d) n → Model C} (h : ∀ r, x r = count 0) :
    Response B (fun r => watch (x r) (v r)) := by
  right; left
  intro r i
  dsimp only [ValueAt]
  rw [h]
  rfl

theorem watch_success {x : Row (Fin d) n → Model C}
    (h : ∀ r, ∃ i : Pos, x r = count i.val) (p : Response B v) :
    Response B (fun r => watch (x r) (v r)) := by
  have k : (fun r => watch (x r) (v r)) = v := funext fun _ => watch_ok (h _) _
  rw [k]
  exact p

theorem watch_state (p : View (Gate B) s)
    (k : ∀ f, Circuit (Gate B) f → (∀ r, Reads (f r) (s r)) → Response B v) :
    Response B (fun r => watch (sample (s r)) (v r)) := by
  rcases p with h|h|⟨f,q,h⟩
  · exact watch_fail (fun r => h r (fun _ => number one))
  · exact watch_zero (fun r => h r (fun _ => number one))
  · exact watch_success (fun r => sample_ok (h r)) (k f q h)

theorem watch_child (p : Response B u)
    (k : ∀ f, Gate B f → (∀ r, Acts (f r) (u r)) → Response B v) :
    Response B (fun r => watch (u (more r (B.ghost,B.ghost)) (count 1)) (v r)) := by
  rcases p with h|h|⟨f,q,h⟩
  · exact watch_fail (fun r => h (more r (B.ghost,B.ghost)) (fun _ => number one))
  · exact watch_zero (fun r => h (more r (B.ghost,B.ghost)) (fun _ => number one))
  · obtain ⟨w,l,e⟩ := extract_gate q h
    refine watch_success ?_ (k w l e)
    intro r
    obtain ⟨i,z,_⟩ := e (more r (B.ghost,B.ghost)) (number one)
    exact ⟨i,z⟩

theorem stop_view (T : Triple (Fin d)) (p : View (Gate B) s) :
    Response B (fun r => stopRaw B r.mode (s r)) := by
  unfold stopRaw
  apply watch_state p
  intro f k h
  apply response_of_gate (stop_gate T k)
  intro r
  have l := stop_acts (h r) B r.mode
  unfold stopRaw at l
  erw [watch_ok (sample_ok (h r))] at l
  exact l

theorem step_view (P : Palette (Fin d)) (a) (p : View (Gate B) s)
    (q : View (Gate B) t) (k : Response B u) :
    Response B (fun r => stepRaw B P a r.mode (s r) (t r) (fun i => u (more r i))) := by
  unfold stepRaw
  apply watch_state p
  intro f b h
  apply watch_state q
  intro g c l
  apply watch_child k
  intro w z j
  apply response_of_gate (step_gate P a b c z)
  intro r
  have m := step_acts (h r) (l r) (w := children w r) (u := fun i => u (more r i))
    (fun i => j (more r i)) B P a r.mode
  unfold stepRaw at m
  have e := child_ok (w := children w r) (u := fun i => u (more r i))
    (fun i => j (more r i)) (B.ghost,B.ghost)
  erw [watch_ok (sample_ok (h r)),watch_ok (sample_ok (l r)),watch_ok e] at m
  exact m

end Matching.Adversary.Arena.Code
