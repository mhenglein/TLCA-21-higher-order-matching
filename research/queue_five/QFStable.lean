import QFRecover
import QFDelay

/-! # An open solution has the same log under every substitution

One auxiliary evaluation doubles every log code, so no good result
can equal 3. A left error admits an arbitrary right result. A
non-error determines the right result exactly.
-/

namespace Matching.Adversary.Five

variable {m : Nat} {M : Queue.Machine m} {Γ Δ : Ctx} {a : Ty}

def Twice (x y : Nat) := x = 3 ∨ x = 2 * y

def evenPrefix (a : Source.Action) (n : Nat) :=
  if n = 3 then 3 else 2 * prefixAction a (n / 2)

theorem even_step (a : Source.Action) (n : Nat) :
    evenPrefix a (2 * n) = 2 * prefixAction a n := by
  rw [evenPrefix,ite_eq_right (by omega),show 2 * n / 2 = n by omega]

def evenCollect (M : Queue.Machine m) : Ops (Move m) (End M) Nat where
  bad := 3
  stop := fun _ u _ => u .a 0
  move := fun a u _ k =>
    let rest := k (set 3 .a id) (black 3)
    k (set 3 .a (constU (u .a (evenPrefix (action a) rest)))) (black 3)

theorem even_enters (M : Queue.Machine m) : Enters (evenCollect M) :=
  fun _ _ _ _ => ⟨_,_,rfl⟩

theorem even_run {F T : Type} {t : Body (Move m) (End M) F T} {r : F} {ρ : T → Option Nat}
    {n : Nat} {p : Trace M} (h : Presents Move.get t r ρ n p)
    (u : F → Frame Nat) (b : T → B Nat) :
    run (evenCollect M) u b void t = u r .a (2 * encodeLog (logOf p)) := by
  induction h with
  | stop d _ =>
    rw [run,reads_frame d _ (even_enters M)]
    rfl
  | skip _ ih =>
    rw [run]
    exact ih _ _
  | keep f _ _ ih =>
    rw [run,reads_frame f _ (even_enters M)]
    simp only [evenCollect] at ih ⊢
    rw [ih]
    simp only [ih,push,set,↓reduceIte,constU,id_eq,even_step]
    rfl

theorem twice_bad (x : Nat) : Twice 3 x := .inl rfl

theorem twice_id : Unary Twice id id := fun _ _ h => h

theorem twice_prefix (a : Source.Action) {x y : Nat} (h : Twice x y) :
    Twice (evenPrefix a x) (prefixAction a y) := by
  rcases h with rfl|rfl
  · exact .inl rfl
  · exact .inr (even_step _ _)

theorem collect_respects (M : Queue.Machine m) :
    Respect Twice (evenCollect M) (collect M) where
  fail := twice_bad _
  stop := fun _ _ _ _ _ h _ => h .a (.inr rfl)
  move := by
    intro m u u' v v' k k' hu hv hk
    have d := twice_bad 3
    have rest := hk (fields_set d (i := .a) twice_id) (tagged_black d)
    apply hk _ (tagged_black d)
    apply fields_set d
    exact fun _ _ _ => hu .a (twice_prefix _ rest)

def LiftTwice : (a : Ty) → Value a → Value a → Prop
  | .atom _, x, y => Twice x y
  | .arr a b, f, g => ∀ x y, LiftTwice a x y → LiftTwice b (f x) (g y)

theorem lost_any (a : Ty) (x : Value a) : LiftTwice a (lost a) x := by
  induction a with
  | atom => exact twice_bad _
  | arr _ _ _ ih => exact fun _ _ _ => ih _

theorem spare_any (e : Assignment Nats Γ) (a : Ty) (x : Value a) :
    LiftTwice a (eval failAt e (spare Γ a)) x := by
  induction a generalizing Γ with
  | atom => exact twice_bad _
  | arr _ _ _ ih => exact fun v _ _ => ih (extend v e) _

theorem term_twice (t : Tm Γ a) (e f : Assignment Nats Γ)
    (h : ∀ {b} (i : Var Γ b), LiftTwice b (e i) (f i)) :
    LiftTwice a (eval failAt e t) (eval failAt f t) := by
  induction t with
  | var x => exact h x
  | con => exact lost_any _ _
  | app _ _ ih ix => exact ih e f h _ _ (ix e f h)
  | lam _ ih =>
    intro x y xy
    apply ih (extend x e) (extend y f)
    intro b i
    cases i with
    | vz => exact xy
    | vs i => exact h i

theorem tuple_twice {a b g h d e s t : U Nat}
    (a' : LiftTwice Un a b) (g' : LiftTwice Un g h)
    (d' : LiftTwice Un d e) (s' : LiftTwice Un s t) :
    Fields Twice (tuple a g d s) (tuple b h e t) := by
  intro i
  cases i
  · exact fun _ _ => a' _ _
  · exact fun _ _ => g' _ _
  · exact fun _ _ => d' _ _
  · exact fun _ _ => s' _ _

theorem invoke_twice {k l : Value (Four a)} (h : LiftTwice (Four a) k l)
    {u v : Frame Nat} (s : Fields Twice u v) :
    LiftTwice a (invoke k u) (invoke l v) :=
  h _ _ (fun _ _ e => s .a e) _ _ (fun _ _ e => s .g e)
    _ _ (fun _ _ e => s .d e) _ _ (fun _ _ e => s .s e)

theorem tag_twice {u v : B Nat} (h : Binary Twice u v) : LiftTwice Bi u v :=
  fun _ _ e _ _ d => h e d

theorem twice_tag {u v : B Nat} (h : LiftTwice Bi u v) : Binary Twice u v :=
  fun _ _ _ _ e d => h _ _ e _ _ d

theorem port_twice (M : Queue.Machine m) (p : Token M) : LiftTwice (portTy p)
    (assignment (evenCollect M) p) (assignment (collect M) p) := by
  have result := collect_respects M
  cases p with
  | stop e =>
    intro a b ha g h hg d e' hd s t hs x y hv
    exact result.stop e (tuple_twice ha hg hd hs) (twice_tag hv)
  | put m =>
    intro a b ha g h hg d e hd s t hs x y hv k l hk
    apply result.move m (tuple_twice ha hg hd hs) (fun _ => twice_tag hv)
    intro u v q r f z
    exact invoke_twice (a := Bi ⇒ Bi ⇒ Gnd) hk f _ _ (tag_twice (z false))
      _ _ (tag_twice (z true))
  | get m =>
    intro a b ha g h hg d e hd s t hs x y hv w z hw k l hk
    apply result.move m (tuple_twice ha hg hd hs)
    · intro j
      cases j
      · exact twice_tag hv
      · exact twice_tag hw
    · intro u v q r f z
      exact invoke_twice (a := Bi ⇒ Gnd) hk f _ _ (tag_twice (z false))

theorem enter_twice (M : Queue.Machine m) (l : Alphabet M) (x y : Value (unknown l))
    (h : LiftTwice (unknown l) x y) :
    LiftTwice OneChild (enterAll (evenCollect M) l x) (enterAll (collect M) l y) := by
  induction l with
  | nil => exact h
  | cons p l ih => exact ih _ _ (h _ _ (port_twice M p))

def outcome (M : Queue.Machine m) (o : Ops (Move m) (End M) Nat)
    (x : Tm [] (GoalTy M)) : Nat :=
  answer o (ports M) (eval failAt blank x) (set 3 .a id) (fun _ _ => 3)

theorem compare_outcomes (M : Queue.Machine m) (X : Tm Γ (GoalTy M)) (τ : Sub Γ []) :
    Twice (outcome M (evenCollect M) (sub shut X)) (outcome M (collect M) (sub τ X)) := by
  have h : LiftTwice (GoalTy M) (eval failAt blank (sub shut X))
      (eval failAt blank (sub τ X)) := by
    rw [eval_sub,eval_sub]
    exact term_twice _ _ _ (fun i => spare_any blank _ _)
  have d := twice_bad 3
  exact invoke_twice (a := Bi ⇒ Gnd) (enter_twice M _ _ _ h)
    (fields_set d (i := .a) twice_id) _ _ (fun _ _ _ _ _ _ => d)

theorem good_outcomes (M : Queue.Machine m) (σ : Sub (Only M) [])
    (h : Solves (equation M) σ) :
    outcome M (evenCollect M) (σ .vz) = 2 * outcome M (collect M) (σ .vz) := by
  obtain ⟨t,b⟩ := uniform_body (ports M) (σ .vz)
  have ok := accepted_of_passes ((solves_body M σ t b).mp h)
  obtain ⟨p,v,_⟩ := accepted_log ok
  unfold outcome
  rw [b _ rfl,b _ rfl,even_run v,collect_run v]
  rfl

/-- Closing the extra parameters by any terms gives the exact same
action log. This does require that the original substitution solves
the equation in the open context. -/
theorem recover_closed_same (M : Queue.Machine m) (σ : Sub (Only M) Γ)
    (h : Conv (sub σ (equation M).lhs) (sub empty (equation M).rhs)) (τ : Sub Γ []) :
    recover M (sub τ (σ .vz)) = recoverOpen M (σ .vz) := by
  have e := h.subst shut
  erw [Powers.closed_sub,sub_sub] at e
  have rel := compare_outcomes M (σ .vz) τ
  have same := good_outcomes M (fun i => sub shut (σ i)) e
  rw [same,Twice] at rel
  have a : outcome M (collect M) (sub τ (σ .vz)) =
      outcome M (collect M) (sub shut (σ .vz)) := by omega
  exact congrArg decodeLog a

/-- Recovery is invariant also under further open substitution. -/
theorem recover_open_same (M : Queue.Machine m) (σ : Sub (Only M) Γ)
    (h : Conv (sub σ (equation M).lhs) (sub empty (equation M).rhs)) (τ : Sub Γ Δ) :
    recoverOpen M (sub τ (σ .vz)) = recoverOpen M (σ .vz) := by
  unfold recoverOpen
  rw [sub_sub]
  exact recover_closed_same M σ h _

/-- The particular closure by spares also reflects conversion to a
numeral. This is about the given open term, beyond existence of a
closed solution. -/
theorem reflect_shut {t : Tm Γ Ch} {n : Nat}
    (h : Conv (sub shut t) (Powers.numeral n)) : Conv t (Powers.numeral n) := by
  have v := Powers.recognize.mpr h
  unfold Powers.observe at v
  erw [eval_sub] at v
  apply by_eval
  intro e
  funext f x
  erw [Powers.eval_numeral]
  have emptyName {Δ : Ctx} (b : Ty) (d : Assignment Powers.Counts Δ) (g : Obj b) :
      Powers.measures f x b (eval Powers.dark d (spare Δ b)) g := by
    induction b generalizing Δ with
    | atom => exact fun _ m => nomatch m
    | arr _ _ _ ih => exact fun u _ _ => ih (extend u d) _
  have step : Powers.measures f x Un Powers.up f := by
    intro y z p j m
    cases y with
    | none => cases m
    | some k =>
      change some (k+1) = some j at m
      cases m
      exact congrArg f (p k rfl)
  have zero : Powers.measures f x Gnd (some 0) x := by
    intro j m
    cases m
    rfl
  exact Powers.measures_term t (fun i => eval Powers.dark Powers.nil (shut i)) e
    (f := f) (x := x) (fun _ => emptyName _ _ _) _ _ step _ _ zero n v

def testOpenRows (M : Queue.Machine m) (σ : Sub (Only M) Γ) :=
  testRows M (fun i => sub shut (σ i))

theorem testOpenRows_iff (M : Queue.Machine m) (σ : Sub (Only M) Γ) :
    testOpenRows M σ = true ↔ Conv (sub σ (equation M).lhs) (sub empty (equation M).rhs) := by
  rw [testOpenRows,testRows_iff]
  constructor
  · intro h
    apply reflect_shut (n := 2)
    erw [sub_sub]
    exact h
  · intro h
    have e := h.subst shut
    erw [Powers.closed_sub,sub_sub] at e
    exact e

end Matching.Adversary.Five
