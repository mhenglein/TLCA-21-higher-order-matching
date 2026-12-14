import AdvDirectRegister

/-! # Direct operations preserve the relation

Both parts of the invariant are needed. Actual capped values come from
the unmodified arithmetic recipes followed by a square. For the circuit
which only predicts small outputs, use the old gates on frozen inputs.
This second circuit no longer mentions any captured numerals. -/

namespace Matching.Adversary.Direct

open Probe Arena Arena.Paths Arena.Code
open Probe.Level (one two big)
open Powers (Model count offset Tape Counts dark black)
open Trim (o U C A)
open Trace (Base)
variable {I J K : Type} {d n m l : Nat} {a b : Ty} {Γ : Ctx}
variable {B : Board (Fin d)}

def timesSquare (f : Wire) : Wire := fun x => ((f one).mul (f one)).mul (f x)

theorem square_acts {f : Wire} {v : Model A} (h : Acts f v) :
    Acts (timesSquare f) (square v) := by
  intro i
  have a : Means (f one) (v (count 1)) := h (number one)
  exact (a.mul a).mul (h i)

theorem finish_acts (B : Board (Fin d)) (m : Mode (Fin d))
    {s v} (h : Reads s v) : Acts (timesSquare (stopAt B m s)) (finishAt B m v) := by
  apply square_acts
  intro i
  rw [← finish_eq (t := s) (w := fun _ => id)]
  exact means_use h h (y := fun _ => id) (fun _ j => Means.id j) i _

theorem visit_acts (B : Board (Fin d)) (P : Palette (Fin d)) (a : Act) (m : Mode (Fin d))
    {s t : Port (Fin d)} {u : Children (Fin d)} {v w f}
    (h : Reads s v) (k : Reads t w) (l : ∀ i, Acts (u i) (f i)) :
    Acts (timesSquare (stepAt B P a m s t u)) (visitAt B P a m v w f) := by
  apply square_acts
  intro i
  rw [← visit_eq]
  exact means_use h k l i _

theorem agrees_of_near {x y v} (h : Means x v) (k : Near y v) : Agrees x y := by
  obtain ⟨i,rfl,rfl⟩ := h
  obtain ⟨j,e,p⟩ := k
  have s := congrFun (congrFun e Powers.up) (some 0)
  rw [read_count,read_count] at s
  exact (Subtype.ext (Option.some.inj s) : i = j).symm ▸ p

theorem approximate_reads {s t : Regs d n I} {v r z} (h : Reads (atEnv (s r) z) v)
    (p : ∀ r x, Agrees (s r x) (t r x)) : ReadsAt (t r) z v :=
  fun x => (exactNear (h x)).weaken (p _ _)

theorem approximate_acts {s t : Expr d n (I ⊕ Unit)} {v r z}
    (h : Acts (unroll (s r) z) v) (p : ∀ r x, Agrees (s r x) (t r x)) : ActsAt (t r) z v :=
  fun i => (exactNear (h i)).weaken (p _ _)

/-- Test the output on a possibly captured input. The gate predicts
the value whenever the actual result is below three. -/
theorem at_input {v : Values d n I A} {y : Values d n I C}
    {f : TestRow d n → (I → Level) → Wire} {w : Wires (Fin d) n}
    (e : Numeric B y) (a : Admitted B w)
    (h : ∀ z t, Acts (f z.1 (grades z.2)) (v z t))
    (k : ∀ z t (i : Pos), Near (w z.1 (grade i)) (v z t (count i.val))) :
    Tested B (fun z t => v z t (y z t)) := by
  obtain ⟨u,⟨g,b,q⟩,l⟩ := e
  have d' : Delivers (fun z t => v z t (y z t)) (fun r x => f r x (u r x)) :=
    fun z t => (h z t).map (l z t)
  intro _ _ h₁ h₂
  refine powers ?_ d' h₁ h₂
  refine ⟨fun r x => w r (g r x),⟨.apply a.gate b.circuit,?_⟩,?_⟩
  · intro r
    exact (a.poly r).plug (v := fun _ => g r) (fun _ => b.poly r)
  · intro r x
    have eq : grades (fun i => number (x i)) = x := funext fun _ => grade_number _
    let z : Place _ _ I := (r,fun i => number (x i))
    let t : Tape := fun _ => none
    let i := number (u r x)
    have p : Acts (f r x) (v z t) := by
      have p' := h z t
      change Acts (f r (grades (fun i => number (x i)))) _ at p'
      rw [eq] at p'
      exact p'
    have r' := agrees_of_near (p i) (k z t i)
    change Agrees (f r x (grade i)) (w r (grade i)) at r'
    rw [show grade i = u r x from grade_number _] at r'
    exact r'.trans ((a.poly r).map (x := fun _ => u r x) (y := fun _ => g r x)
      (fun _ => q r x))

abbrev Finish (d : Nat) := Box d ⇒ A
abbrev Visit (d : Nat) := Box d ⇒ Box d ⇒ Branch d ⇒ A
/- The extra register used to be obtained by escaping from the outer
callback. With direct returns we supply it explicitly. -/
abbrev Goal (d : Nat) := Box d ⇒ Box d ⇒ Finish d ⇒ Visit d ⇒ Visit d ⇒ Visit d ⇒ A

def halt (B : Board (Fin d)) (m : Mode (Fin d)) : Model (Finish d) := fun s y =>
  test y (test (sample s) (finishAt B m s y))

def action (B : Board (Fin d)) (P : Palette (Fin d)) (a : Act) (m : Mode (Fin d))
    (g : Fin d) : Model (Visit d) := fun s t h y =>
  test y (test (sample s) (test (sample t) (test (tryChild m g h)
    (visitAt B P a m s t (call m h) y))))

theorem halt_test (T : Triple (Fin d)) {s : Values d n I (Box d)} {y : Values d n I C}
    (p : Safe B (Box d) s) (r : Safe B C y) :
    Tested B (fun z t => halt B z.1.mode (s z t) (y z t)) := by
  unfold halt
  apply checked r
  intro e
  apply checked (sample_safe p)
  intro j
  obtain ⟨v,⟨v',c,k⟩,l⟩ := register p j
  apply at_input e (admit_stop T c) (v := fun z t => finishAt B z.1.mode (s z t))
    (f := fun r x => timesSquare (stopAt B r.mode (atEnv (v r) x)))
  · exact fun z t => finish_acts _ _ (l z t)
  · exact fun z t => finish_near c (approximate_reads (l z t) k)

theorem action_test (P : Palette (Fin d)) (a : Act) {s t : Values d n I (Box d)}
    {h : Values d n I (Branch d)} {y : Values d n I C}
    (p : Safe B (Box d) s) (q : Safe B (Box d) t) (l : Safe B (Branch d) h)
    (r : Safe B C y) :
    Tested B (fun z b => action B P a z.1.mode (z.1.slots none) (s z b) (t z b) (h z b)
      (y z b)) := by
  unfold action
  apply checked r
  intro e
  apply checked (sample_safe p)
  intro j
  apply checked (sample_safe q)
  intro k
  apply checked (child_safe l)
  intro o'
  obtain ⟨u,⟨u',cu,ku⟩,hu⟩ := register p j
  obtain ⟨v,⟨v',cv,kv⟩,hv⟩ := register q k
  obtain ⟨w,⟨w',cw,kw⟩,hw⟩ := child l o'
  apply at_input e (admit_step P a cu cv cw)
    (v := fun z b => visitAt B P a z.1.mode (s z b) (t z b) (call z.1.mode (h z b)))
    (f := fun r x => timesSquare (stepAt B P a r.mode (atEnv (u r) x)
      (atEnv (v r) x) (fun i => unroll (w (more r i)) x)))
  · exact fun z b => visit_acts _ _ _ _ (hu z b) (hv z b) (hw z b)
  · exact fun z b => visit_near P a cu cv cw (approximate_reads (hu z b) ku)
      (approximate_reads (hv z b) kv) (fun i => approximate_acts (hw z b i) kw)

theorem good_halt (T : Triple (Fin d)) :
    Good (n := n) (I := I) B (Finish d) (fun z _ => halt B z.1.mode) := by
  intro m J f s hs ps l K g x hx px
  apply goodC
  intro u L r
  have a := ((Safe.mk hs ps).change g).change r
  have b := (Safe.mk hx px).change r
  exact @halt_test _ _ _ B T _ _ a b

theorem good_action (P : Palette (Fin d)) (a : Act) :
    Good (n := n) (I := I) B (Visit d)
      (fun z _ => action B P a z.1.mode (z.1.slots none)) := by
  intro _ _ f s hs ps _ _ g t ht pt _ _ k h hh ph _ _ j x hx px
  apply goodC
  intro _ _ r
  have p := ((((Safe.mk hs ps).change g).change k).change j).change r
  have q := (((Safe.mk ht pt).change k).change j).change r
  have u := ((Safe.mk hh ph).change j).change r
  have b := (Safe.mk hx px).change r
  exact @action_test _ _ _ B P a _ _ _ _ p q u b

/-! All the operations are ordinary simply typed terms. A child call
is now just application to two registers. No list of saved answers or
separate continuation type occurs here. -/

open Powers (numeral nil)

/- Bind the body once. All three arithmetic uses point to the binder. -/
def squareOp : Tm Γ (A ⇒ A) :=
  let v : Tm (C :: A :: Γ) A := .var (.vs .vz)
  let t := Tm.app v (numeral 1)
  .lam (.lam (Powers.join (Powers.join t t) (.app v (.var .vz))))

def squareTm (v : Tm Γ A) (x : Tm Γ C) : Tm Γ C := .app (.app squareOp v) x

def endBody (B : Board (Fin d)) (m : Mode (Fin d)) (s : StateTm d Γ) (x : Tm Γ C) :=
  testTm x (testTm (sampleTm s) (squareTm
    (bodyTm s s (fun _ => .lam (.var .vz)) (Arena.Code.finish B m)) x))

def callTm (m : Mode (Fin d)) (h : Tm Γ (Branch d)) : RepliesTm d Γ :=
  fun i => .app (.app h (tokenTm m i.1)) (tokenTm m i.2)

def actBody (B : Board (Fin d)) (P : Palette (Fin d)) (a : Act) (m : Mode (Fin d))
    (g : Fin d) (s t : StateTm d Γ) (h : Tm Γ (Branch d)) (x : Tm Γ C) :=
  let u := callTm m h
  testTm x (testTm (sampleTm s) (testTm (sampleTm t)
    (testTm (.app (u (g,g)) (numeral 1)) (squareTm (bodyTm s t u (visit B P a m)) x))))

def haltTm (B : Board (Fin d)) (m : Mode (Fin d)) : Tm Γ (Finish d) :=
  .lam (.lam (endBody B m (.var (.vs .vz)) (.var .vz)))

def actionTm (B : Board (Fin d)) (P : Palette (Fin d)) (a : Act) (m : Mode (Fin d))
    (g : Fin d) : Tm Γ (Visit d) :=
  .lam (.lam (.lam (.lam (actBody B P a m g (.var (.vs (.vs (.vs .vz))))
    (.var (.vs (.vs .vz))) (.var (.vs .vz)) (.var .vz)))))

theorem eval_square (e : Assignment Counts Γ) (v : Tm Γ A) (x : Tm Γ C) :
    eval dark e (squareTm v x) = square (eval dark e v) (eval dark e x) := by
  let z : Assignment Counts (C :: A :: Γ) :=
    extend (eval dark e x) (extend (eval dark e v) e)
  let t : Tm (C :: A :: Γ) A := .var (.vs .vz)
  have l : Denotes z (.app t (numeral 1)) (eval dark e v (count 1)) :=
    congrArg (eval dark e v) (eval_n z 1)
  exact denotes_mul z (denotes_mul z l l) (y := .app t (.var .vz)) rfl

theorem eval_endBody (e : Assignment Counts Γ) (B : Board (Fin d)) (m : Mode (Fin d))
    (s : StateTm d Γ) (x : Tm Γ C) :
    eval dark e (endBody B m s x) = halt B m (eval dark e s) (eval dark e x) := by
  rw [endBody,eval_test,eval_test,eval_sample,eval_square,eval_body]
  rfl

theorem eval_call (e : Assignment Counts Γ) (m : Mode (Fin d)) (h : Tm Γ (Branch d)) :
    (fun i => eval dark e (callTm m h i)) = call m (eval dark e h) := by
  funext i
  exact congr (congrArg (eval dark e h) (eval_token e m i.1)) (eval_token e m i.2)

theorem eval_actBody (e : Assignment Counts Γ) (B : Board (Fin d)) (P : Palette (Fin d))
    (a : Act) (m : Mode (Fin d)) (g : Fin d) (s t : StateTm d Γ) (h : Tm Γ (Branch d))
    (x : Tm Γ C) : eval dark e (actBody B P a m g s t h x) =
    action B P a m g (eval dark e s) (eval dark e t) (eval dark e h) (eval dark e x) := by
  have l : eval dark e (.app (callTm m h (g,g)) (numeral 1)) =
      tryChild m g (eval dark e h) :=
    congr (congrFun (eval_call e m h) (g,g)) (eval_n e 1)
  unfold actBody
  dsimp only
  rw [eval_test,eval_test,eval_test,eval_test,eval_sample,eval_sample,l,eval_square,
    eval_body,eval_call]
  rfl

theorem eval_halt (e : Assignment Counts Γ) (B : Board (Fin d)) (m : Mode (Fin d)) :
    eval dark e (haltTm B m) = halt B m := by
  funext s x
  exact eval_endBody (extend (a := C) x (extend (a := Box d) s e)) B m
    (.var (.vs .vz)) (.var .vz)

theorem eval_action (e : Assignment Counts Γ) (B : Board (Fin d)) (P : Palette (Fin d))
    (a : Act) (m : Mode (Fin d)) (g : Fin d) :
    eval dark e (actionTm B P a m g) = action B P a m g := by
  funext s t h x
  exact eval_actBody (extend (a := C) x (extend (a := Branch d) h
    (extend (a := Box d) t (extend (a := Box d) s e)))) B P a m g
    (.var (.vs (.vs (.vs .vz)))) (.var (.vs (.vs .vz))) (.var (.vs .vz)) (.var .vz)

def run (B : Board (Fin d)) (P : Palette (Fin d)) (v : Model (Goal d))
    (r : TestRow d 1) : Model A :=
  let op := fun a => action B P a r.mode (r.slots none)
  v (token r.mode (r.slots none)) (token r.mode (r.slots (some 0))) (halt B r.mode)
    (op (.put true)) (op (.put false)) (op .get)

def runTm (B : Board (Fin d)) (P : Palette (Fin d)) (v : Tm Γ (Goal d))
    (r : TestRow d 1) : Tm Γ A :=
  let op := fun a => actionTm (Γ := Γ) B P a r.mode (r.slots none)
  .app (.app (.app (.app (.app (.app v (tokenTm r.mode (r.slots none))) (tokenTm r.mode (r.slots (some 0)))) (haltTm B r.mode))
    (op (.put true))) (op (.put false))) (op .get)

theorem eval_run (e : Assignment Counts Γ) (B : Board (Fin d)) (P : Palette (Fin d))
    (v : Tm Γ (Goal d)) (r : TestRow d 1) :
    eval dark e (runTm B P v r) = run B P (eval dark e v) r := by
  exact congr (congr (congr (congr (congr (congrArg (eval dark e v) (eval_token _ _ _))
    (eval_token _ _ _))
    (eval_halt _ _ _)) (eval_action _ _ _ _ _ _)) (eval_action _ _ _ _ _ _))
      (eval_action _ _ _ _ _ _)

theorem run_safe (B : Board (Fin d)) (P : Palette (Fin d)) (v : Tm [] (Goal d)) :
    Safe (n := 1) (I := I) B A (fun z _ => run B P (eval dark nil v) z.1) := by
  have h : Safe (n := 1) (I := I) B (Goal d) (fun _ _ => eval dark nil v) :=
    term v (fun _ _ => nil) (fun i => nomatch i)
  have p : Safe (n := 1) (I := I) B (Finish d) (fun z _ => halt B z.1.mode) :=
    ⟨fun _ _ => closed_regular ⟨_,eval_halt nil _ _⟩,good_halt P.triple⟩
  have q (a : Act) : Safe (n := 1) (I := I) B (Visit d)
      (fun z _ => action B P a z.1.mode (z.1.slots none)) :=
    ⟨fun _ _ => closed_regular ⟨_,eval_action nil _ _ _ _ _⟩,good_action _ _⟩
  exact ((((((h.app (safe_token none)).app (safe_token (some 0))).app p).app (q (.put true))).app
    (q (.put false))).app (q .get))

end Matching.Adversary.Direct
