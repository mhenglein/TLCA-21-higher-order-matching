import AdvBareWitness

/-! # Compressing the test list to one fixed pure target -/

/-! Collapse every row to one step on a three-valued counter.
    An accepted step must reflect the value two. Squaring prevents
    a hot constant from replacing the two supplied by the tail. -/
namespace Matching.Adversary.Arena.Code.Pack

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

inductive Kind where
  | close
  | guard
  | hit

abbrev Item (D : Type) := Kind × Row D 1

def script (B : Board D) (P : Palette D) : List (Item D) :=
  (.close,kill B) ::
    ((acceptRows B P).map (fun r => (.hit,r)) ++ (guardRows P).map (fun r => (.guard,r)))

def probe : Kind → Wire → Level
  | .close, w => w two
  | .guard, w | .hit, w => w one

def tail : Kind → Wire → Level → Level
  | .hit, w => w
  | .guard, _ | .close, _ => id

def step (k : Kind) (w : Wire) (x : Level) :=
  let a := probe k w
  (a.mul a).mul (tail k w x)

def required : Kind → Wire → Prop
  | .close, w => w two = one
  | .guard, w => w one = one
  | .hit, w => Fix w

theorem square_two (x y : Level) :
    (x.mul x).mul y = two ↔ x = one ∧ y = two := by
  cases x <;> cases y <;> decide

theorem detect {w : Wire} (s : Shape w) (k : Kind) (x : Level) :
    step k w x = two ↔ required k w ∧ x = two := by
  unfold step
  rw [square_two]
  cases k with
  | close | guard => rfl
  | hit =>
    change w one = one ∧ w x = two ↔ Fix w ∧ x = two
    constructor
    · rintro ⟨a,b⟩
      cases s with
      | blank => cases b
      | direct => exact ⟨id_fix,b⟩
      | raised => cases x <;> cases b
      | hot h => exact (h _ a).elim
    · rintro ⟨a,rfl⟩
      exact a

def score (f : Wires D 1) (l : List (Item D)) :=
  l.foldr (fun i x => step i.1 (f i.2) x) two

theorem score_iff {f : Wires D 1} (s : ∀ r, Shape (f r)) (l : List (Item D)) :
    score f l = two ↔ ∀ i ∈ l, required i.1 (f i.2) := by
  induction l with
  | nil => simp [score]
  | cons i l ih =>
    change step i.1 (f i.2) (score f l) = two ↔ _
    rw [detect (s _),ih,List.forall_mem_cons]

theorem passes (s : ∀ r, Shape (f r)) :
    score f (script B P) = two ↔ Pass B (request B) f := by
  rw [score_iff s]
  simp only [script,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,
    required,acceptRows_iff,guardRows_iff]
  exact ⟨fun ⟨k,h,g⟩ => ⟨fun {_} => h _,fun {_} => g _,k⟩,
    fun a => ⟨a.close,fun _ h => a.yes h,fun _ g => a.no g⟩⟩

end Matching.Adversary.Arena.Code.Pack

/-! The finite score is exact on extracted positive data. In the
    other two uniform cases the first check rejects immediately. -/
namespace Matching.Adversary.Arena.Code.Pack

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

def mark : Kind → Model A → Model C
  | .close, h => h (count 2)
  | .guard, h | .hit, h => h (count 1)

def next : Kind → Model A → Model C → Model C
  | .hit, h => h
  | .close, _ | .guard, _ => id

def applyStep (k : Kind) (h : Model A) (x : Model C) : Model C :=
  let a := mark k h
  pass a (mult (mult a a) (next k h x))

def total (v : Results d 1) (l : List (Item (Fin d))) :=
  l.foldr (fun i x => applyStep i.1 (v i.2) x) (count 2)

theorem measured {w : Wire} {h : Model A} (a : Acts w h) (k : Kind) {x t}
    (b : Means x t) : Means (step k w x) (applyStep k h t) := by
  have l : Means (probe k w) (mark k h) := by
    cases k
    · exact a.map Means.double
    · exact a.map Means.unit
    · exact a.map Means.unit
  have r : Means (tail k w x) (next k h t) := by
    cases k
    · exact b
    · exact b
    · exact a.map b
  have j := (l.mul l).mul r
  obtain ⟨i,p,_⟩ := l
  unfold applyStep
  dsimp only
  rw [p,pass_pos]
  rw [p] at j
  exact j

theorem exact_total (p : ∀ r, Acts (f r) (v r)) (l : List (Item (Fin d))) :
    Means (score f l) (total v l) := by
  induction l with
  | nil => exact Means.double
  | cons i _ ih => exact measured (p _) i.1 ih

theorem reads_two {x t} (p : Means x t) :
    observeEnd t = some 2 ↔ x = two := by
  constructor
  · obtain ⟨i,rfl,rfl⟩ := p
    unfold observeEnd
    rw [read_count]
    intro e
    exact congrArg Level.of (Option.some.inj e : i.val = 2)
  · rintro rfl
    rw [p.small (by decide)]
    exact read_count 2

theorem total_iff (p : Term (language B) A v) :
    observeEnd (total v (script B P)) = some 2 ↔
      ∀ j ∈ trials B P, readAt j.input (v j.row) = some j.goal.num := by
  rcases term_view (d := 1) (basis B) p with bad|zero|⟨w,k,t⟩
  · have h : ∀ y, v (kill B) (count 2) id y = none :=
      bad (kill B) (fun _ => number two)
    have a : readAt two (v (kill B)) ≠ some 1 := by
      intro q
      have l := read_exact (realizes.app (term_closed (basis B) p (kill B)) (count_closed 2)) q
      have e := h (some 0)
      rw [l,id_count] at e
      cases e
    constructor
    · intro e
      change v (kill B) (count 2) id _ = some 2 at e
      exact nomatch (h _).symm.trans e
    · intro e
      exact (a (e ⟨kill B,two,one⟩ List.mem_cons_self)).elim
  · have h : v (kill B) (count 2) = count 0 :=
      zero (kill B) (fun _ => number two)
    constructor
    · intro e
      change v (kill B) (count 2) id (v (kill B) (count 2) _ (some 0)) = some 2 at e
      rw [h] at e
      cases e
    · intro e
      have q : v (kill B) (count 2) Powers.up (some 0) = some 1 :=
        e ⟨kill B,two,one⟩ List.mem_cons_self
      rw [h] at q
      cases q
  · obtain ⟨g,b,a⟩ := extract_gate k t
    exact (reads_two (exact_total a _)).trans ((passes b.shape).trans (read_pass a).symm)

end Matching.Adversary.Arena.Code.Pack

/-! The fold uses one call of the unknown per item. Each returned
    function is shared between both tests at a positive row. -/
namespace Matching.Adversary.Arena.Code.Pack

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

def markTm (k : Kind) (h : Tm Γ A) : Tm Γ C :=
  .app h (numeral (match k with | .close => 2 | _ => 1))

def nextTm (k : Kind) (h : Tm Γ A) (x : Tm Γ C) : Tm Γ C :=
  match k with
  | .hit => .app h x
  | _ => x

def stepTm (k : Kind) (h : Tm Γ A) (x : Tm Γ C) : Tm Γ C :=
  let y := markTm k h
  passTm y (Powers.join (Powers.join y y) (nextTm k h x))

def link (k : Kind) : Tm Γ (Out ⇒ Target ⇒ Target) :=
  .lam (.lam (.lam
    (.app (.var (.vs (.vs .vz))) (.lam
      (.app (.var (.vs (.vs .vz))) (.lam
        (.app (.var (.vs (.vs .vz))) (stepTm k (.var (.vs .vz)) (.var .vz)))))))))

def unitTm : Tm Γ Target := .lam (.app (.var .vz) (numeral 2))

def add (B : Board (Fin d)) (P : Palette (Fin d)) (i : Item (Fin d))
    (t : Tm [Unknown d] Target) : Tm [Unknown d] Target :=
  .app (.app (link i.1) (call B P i.2 (.var .vz))) t

def collect (B : Board (Fin d)) (P : Palette (Fin d)) (l : List (Item (Fin d))) :=
  l.foldr (add B P) unitTm

theorem eval_step (k : Kind) (e : Assignment Counts Γ) (h : Tm Γ A) (x : Tm Γ C) :
    eval dark e (stepTm k h x) = applyStep k (eval dark e h) (eval dark e x) := by
  have a : eval dark e (markTm k h) = mark k (eval dark e h) := by
    cases k <;> exact congrArg (eval dark e h) (eval_n e _)
  have b : eval dark e (nextTm k h x) = next k (eval dark e h) (eval dark e x) := by
    cases k <;> rfl
  unfold stepTm
  rw [eval_pass]
  change pass (eval dark e (markTm k h)) (mult (mult (eval dark e (markTm k h))
    (eval dark e (markTm k h))) (eval dark e (nextTm k h x))) = _
  rw [a,b]
  rfl

theorem eval_link (k : Kind) (e : Assignment Counts Γ)
    (u : Model Out) (t : Model Target) (c : Model EndObs) :
    eval dark e (link k) u t c = u (fun h => t (fun x => c (applyStep k h x))) := by
  let r : Assignment Counts (EndObs :: Target :: Out :: Γ) :=
    extend c (extend t (extend u e))
  apply congrArg u
  funext h
  apply congrArg t
  funext x
  let s : Assignment Counts (C :: A :: EndObs :: Target :: Out :: Γ) :=
    extend x (extend h r)
  exact congrArg c (eval_step k s (.var (.vs .vz)) (.var .vz))

theorem eval_add (B : Board (Fin d)) (P : Palette (Fin d)) (i : Item (Fin d))
    (t : Tm [Unknown d] Target) (e : Assignment Counts [Unknown d]) (c : Model EndObs) :
    eval dark e (add B P i t) c =
      execute (engine B P) (e .vz) i.2 (fun h =>
        eval dark e t (fun x => c (applyStep i.1 h x))) := by
  change eval dark e (link i.1) (eval dark e (call B P i.2 (.var .vz))) (eval dark e t) c = _
  rw [eval_link,eval_call]
  rfl

theorem eval_collect (e : Assignment Counts [Unknown d])
    (p : ∀ r (k : Model Obs), execute (engine B P) (e .vz) r k = k (v r))
    (l : List (Item (Fin d))) (c : Model EndObs) :
    eval dark e (collect B P l) c = c (total v l) := by
  induction l generalizing c with
  | nil => exact congrArg c (eval_n (extend c e) 2)
  | cons i l ih =>
    change eval dark e (add B P i (collect B P l)) c = _
    rw [eval_add]
    exact (p i.2 _).trans (ih (fun x => c (applyStep i.1 (v i.2) x)))

end Matching.Adversary.Arena.Code.Pack

/-! The right side is always λf x g. g (f (f x)). It has order
    three, the type of g changing the data atom to the answer atom. -/
namespace Matching.Adversary.Arena.Code.Pack

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

abbrev Result := U ⇒ o ⇒ (o ⇒ Ans) ⇒ Ans

def readout : Tm Γ (Target ⇒ Result) :=
  .lam (.lam (.lam (.lam (.app (.var (.vs (.vs (.vs .vz)))) (.lam
    (.app (.var (.vs .vz))
      (.app (.app (.var .vz) (.var (.vs (.vs (.vs .vz))))) (.var (.vs (.vs .vz))))))))))

def answer2 : Tm [] Result :=
  .lam (.lam (.lam (.app (.var .vz)
    (.app (.var (.vs (.vs .vz))) (.app (.var (.vs (.vs .vz))) (.var (.vs .vz)))))))

theorem test (t : Tm [] Target) :
    Conv (.app readout t) answer2 ↔ eval dark nil t observeEnd = some 2 := by
  constructor
  · intro h
    exact congrArg (fun w : Model Result => w Powers.up (some 0) id) (h.semantic dark nil)
  · intro h
    exact (Conv.app (Conv.refl readout) ((recognizeEnd t 2).mp h)).trans (conv_iff.mpr rfl)

def packed (B : Board (Fin d)) (P : Palette (Fin d)) : Problem :=
  ⟨[Unknown d],Result,.app readout (collect B P (script B P)),answer2⟩

def fixed (M : Queue.Machine m) := packed (board M) (canonical (m+6))

theorem packed_test (B : Board (Fin d)) (P : Palette (Fin d)) (σ : Sub [Unknown d] []) :
    Solves (packed B P) σ ↔
      eval dark (fun i => eval dark nil (σ i)) (collect B P (script B P)) observeEnd = some 2 := by
  change Conv (.app readout (sub σ (collect B P (script B P)))) answer2 ↔ _
  rw [test,eval_sub]

theorem packed_iff (B : Board (Fin d)) (P : Palette (Fin d)) (σ : Sub [Unknown d] []) :
    Solves (packed B P) σ ↔ Solves (equation B P) σ := by
  rw [packed_test,solve_iff]
  let e : Assignment Counts [Unknown d] := fun i => eval dark nil (σ i)
  rcases extract_control (valid B P) (σ .vz) with bad|⟨u,p,h⟩
  · constructor
    · intro a
      unfold script collect at a
      rw [List.foldr_cons,eval_add] at a
      exact nomatch (bad _ _).symm.trans a
    · intro a
      exact nomatch (bad _ _).symm.trans (a ⟨kill B,two,one⟩ List.mem_cons_self)
  · rw [eval_collect (B := B) (P := P) (v := u) e h,total_iff p]
    exact forall_congr' fun j => forall_congr' fun _ => by rw [h]

theorem fixed_equiv (M : Queue.Machine m) :
    Solvable (instanceOf M) ↔ Solvable (fixed M) :=
  exists_congr fun _ => (packed_iff _ _ _).symm

theorem fixed_reduction (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ Solvable (fixed M) :=
  (reduction M).trans (fixed_equiv M)

theorem pure_fixed (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ PureSolvable (fixed M) := by
  constructor
  · intro h
    obtain ⟨σ,q,s⟩ := (pure_reduction M).mp h
    exact ⟨σ,(packed_iff _ _ _).mpr q,s⟩
  · exact fun h => (fixed_reduction M).mpr (pure_implies h)

end Matching.Adversary.Arena.Code.Pack

/-! Constant-free matching against a single fixed term at order three. -/
namespace Matching.Adversary.Arena.Code.Pack

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

theorem bare_step (k : Kind) {h : Tm Γ A} {x : Tm Γ C} (p : Bare h) (q : Bare x) :
    Bare (stepTm k h x) := by
  have a : Bare (markTm k h) := ⟨p,bare_numeral _⟩
  have r : Bare (nextTm k h x) := by
    cases k
    · exact q
    · exact q
    · exact ⟨p,q⟩
  exact bare_pass a (bare_join (bare_join a a) r)

theorem bare_link (k : Kind) : Bare (link (Γ := Γ) k) :=
  ⟨two_out,two_target,⟨two_C,two_ans⟩,True.intro,two_A,True.intro,two_C,True.intro,
    bare_step k True.intro True.intro⟩

theorem bare_collect (B : Board (Fin d)) (P : Palette (Fin d)) (l) :
    Bare (collect B P l) := by
  induction l with
  | nil => exact ⟨⟨two_C,two_ans⟩,True.intro,bare_numeral _⟩
  | cons i l ih => exact ⟨⟨bare_link _,bare_call _ _ _ True.intro⟩,ih⟩

theorem two_result : Two Result := ⟨two_U,two_o,⟨two_o,two_ans⟩,two_ans⟩

theorem bare_readout : Bare (readout (Γ := Γ)) :=
  ⟨two_target,two_U,two_o,⟨two_o,two_ans⟩,True.intro,two_C,True.intro,
    ⟨True.intro,True.intro⟩,True.intro⟩

theorem bare_answer2 : Bare answer2 :=
  ⟨two_U,two_o,⟨two_o,two_ans⟩,True.intro,True.intro,True.intro,True.intro⟩

theorem pure_packed (B : Board (Fin d)) (P : Palette (Fin d)) : PureInput (packed B P) := by
  have l : Bare (.app readout (collect B P (script B P))) :=
    ⟨bare_readout,bare_collect _ _ _⟩
  refine ⟨?_,singleton_two d,two_result,all_two l (singleton_two d),
    all_two bare_answer2 empty_two⟩
  change symbols (.app readout (collect B P (script B P))) ++ symbols answer2 = []
  rw [no_symbol l,no_symbol bare_answer2]
  rfl

def Restricted (Q : Problem) :=
  PureInput Q ∧ (∃ a, Q.unknowns = [a] ∧ a.order = 8) ∧
    Q.result = Result ∧ Q.result.order = 3 ∧ HEq Q.rhs answer2

theorem fixed_shape (M : Queue.Machine m) : Restricted (fixed M) :=
  ⟨pure_packed _ _,⟨_,rfl,unknown_order _⟩,rfl,rfl,HEq.rfl⟩

theorem fixed_all (M : Queue.Machine m) :
    Restricted (fixed M) ∧ (Solvable (fixed M) ↔ PureSolvable (fixed M)) ∧
      (Solvable (fixed M) ↔ OpenSolvable (fixed M)) :=
  ⟨fixed_shape M,(fixed_reduction M).symm.trans (pure_fixed M),(Matching.open_iff _).symm⟩

end Matching.Adversary.Arena.Code.Pack
