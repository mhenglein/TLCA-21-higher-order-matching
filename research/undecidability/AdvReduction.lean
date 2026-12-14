import AdvAcceptance
import AdvArenaBridge

/-! # Queue acceptance and a single matching equation -/

/-! Package any finite set of tests without adding rigid constants.
Rigid symbols occur only in the proof of injectivity, as arguments
to the Church list. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}

abbrev Bundle (a : Ty) := (a ⇒ Ans ⇒ Ans) ⇒ Ans ⇒ Ans

def consOp : Tm Γ (a ⇒ Bundle a ⇒ Bundle a) :=
  .lam (.lam (.lam (.lam
    (.app (.app (.var (.vs .vz)) (.var (.vs (.vs (.vs .vz)))))
      (.app (.app (.var (.vs (.vs .vz))) (.var (.vs .vz))) (.var .vz))))))

def cellTm (x : Tm Γ a) (y : Tm Γ (Bundle a)) : Tm Γ (Bundle a) :=
  .app (.app consOp x) y

def bundle (f : X → Tm Γ a) : List X → Tm Γ (Bundle a)
  | [] => .lam (.lam (.var .vz))
  | i :: l => cellTm (f i) (bundle f l)

def unpack (t : Tm Γ (Bundle a)) : Tm Γ Ans := .app (.app t (.con 1)) (.con 0)

theorem unpack_cell (x : Tm Γ a) (y : Tm Γ (Bundle a)) :
    Conv (unpack (cellTm x y)) (consTest x (unpack y)) := by
  apply by_eval
  intro _
  rfl

theorem unpack_tail {x x' : Tm Γ a} {y y' : Tm Γ (Bundle a)}
    (h : Conv (unpack (cellTm x y)) (unpack (cellTm x' y'))) :
    Conv x x' ∧ Conv (unpack y) (unpack y') :=
  cons_eq.mp ((unpack_cell x y).symm.trans (h.trans (unpack_cell x' y')))

theorem sub_bundle (f : X → Tm Γ a) (l : List X) (σ : Sub Γ Δ) :
    sub σ (bundle f l) = bundle (fun i => sub σ (f i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change cellTm (sub σ (f i)) (sub σ (bundle f l)) = _
    rw [ih]
    rfl

theorem components (f g : X → Tm Γ a) (l : List X)
    (h : Conv (unpack (bundle f l)) (unpack (bundle g l))) :
    ∀ i ∈ l, Conv (f i) (g i) := by
  induction l with
  | nil => exact fun _ k => nomatch k
  | cons i l ih =>
    obtain ⟨p,q⟩ := unpack_tail (x := f i) (x' := g i) (y := bundle f l) (y' := bundle g l) h
    exact List.forall_mem_cons.mpr ⟨p,ih q⟩

theorem bundle_iff (f g : X → Tm Γ a) (l : List X) :
    Conv (bundle f l) (bundle g l) ↔ ∀ i ∈ l, Conv (f i) (g i) := by
  constructor
  · intro h
    exact components _ _ _ (.app (.app h (.refl _)) (.refl _))
  · intro h
    induction l with
    | nil => exact .refl _
    | cons i l ih =>
      obtain ⟨p,q⟩ := List.forall_mem_cons.mp h
      exact .app (.app (.refl consOp) p) (ih q)

end Matching.Adversary.Arena.Code

/-! A fresh observer at the answer atom recognizes exactly the Church
numeral supplied to it. The auxiliary relation counts only at the data
atom. It imposes no conditions at other atoms. -/
namespace Matching.Adversary.Arena

open Trim
open Matching
open Powers (Model dark nil numeral observe)

abbrev EndObs := Trim.C ⇒ Ans

def expected (n : Nat) : Tm [] (EndObs ⇒ Ans) :=
  .lam (.app (.var .vz) (Powers.numeral n))

def observeEnd : Powers.Model EndObs := fun c => c Powers.up (some 0)

def measuresEnd (f : Spine → Spine) (x : Spine) : (a : Ty) → Model a → Obj a → Prop
  | .atom i, v, t =>
      if i = 0 then ∀ n, v = some n → t = Powers.power f n x else True
  | .arr a b, u, v => ∀ y z, measuresEnd f x a y z → measuresEnd f x b (u y) (v z)

theorem dark_related_end (f : Spine → Spine) (x : Spine) (a : Ty) (v : Obj a) :
    measuresEnd f x a (Powers.black a) v := by
  induction a with
  | atom i =>
      by_cases h : i = 0
      · subst i
        intro n q
        cases q
      · simp [measuresEnd,h]
  | arr _ _ _ ih => exact fun _ _ _ => ih _

theorem measuresEnd_term (t : Tm Γ a) (e : Assignment Powers.Counts Γ)
    (g : Assignment Tree Γ)
    (h : ∀ {b} (j : Var Γ b), measuresEnd f x b (e j) (g j)) :
    measuresEnd f x a (eval Powers.dark e t) (eval rigid g t) := by
  induction t with
  | var j => exact h j
  | con => exact dark_related_end _ _ _ _
  | app _ _ ih k => exact ih e g h _ _ (k e g h)
  | lam _ ih =>
      intro u v p
      apply ih (extend u e) (extend v g)
      intro _ j
      cases j with
      | vz => exact p
      | vs i => exact h i

theorem observer_related (f : Spine → Spine) (x : Spine) (c : Obj EndObs) :
    measuresEnd f x EndObs observeEnd c := by
  intro y z h
  trivial

theorem unary_related (f : Spine → Spine) (x : Spine) :
    measuresEnd f x U Powers.up f := by
  intro y z h
  intro n q
  cases y with
  | none => cases q
  | some j =>
      change some (j + 1) = some n at q
      cases q
      exact congrArg f (h j rfl)

theorem endpoint_related (f : Spine → Spine) (x : Spine) :
    measuresEnd f x o (some 0) x := by
  intro n h
  cases h
  rfl

theorem head_ans {a : Ty} (v : Tm [EndObs] (a ⇒ Ans)) (h : Head v) :
    (a = Trim.C ∧ HEq v (Tm.var (Var.vz : Var [EndObs] EndObs))) ∨
      eval Powers.dark (extend observeEnd Powers.nil) v = Powers.black (a ⇒ Ans) := by
  let P : {Γ : Ctx} → {b : Ty} → Tm Γ b → Prop :=
    fun {Γ} {b} z =>
      ∀ (e : Assignment Powers.Counts Γ), Γ = [EndObs] →
        (b = EndObs ∧ HEq z (Tm.var (Var.vz : Var [EndObs] EndObs))) ∨
        (b = Ans ∧ ∃ u : Tm [EndObs] Trim.C,
          HEq z (Tm.app (Tm.var (Var.vz : Var [EndObs] EndObs)) u)) ∨
        eval Powers.dark e z = Powers.black b
  have q : P v := by
    refine @Head.rec
      (motive_1 := fun {_} {_} _ _ => True)
      (motive_2 := fun {_} {_} z _ => P z)
      ?_ ?_ ?_ ?_ ?_ [EndObs] (a ⇒ Ans) v h
    · intro Γ₀ i₀ t₀ h₀ ih
      trivial
    · intro a₀ Γ₀ b₀ t₀ l₀ ih
      trivial
    · intro Γ₀ a₀ j e hΓ
      subst Γ₀
      cases j with
      | vz => exact Or.inl ⟨rfl,HEq.rfl⟩
      | vs j => exact nomatch j
    · intro Γ₀ a₀ i₀ e hΓ
      exact Or.inr (Or.inr rfl)
    · intro Γ₀ a₀ b₀ f₀ s₀ hf hs ihf ihs e hΓ
      subst Γ₀
      rcases ihf e rfl with ⟨q,equiv⟩ | ⟨q,equiv⟩ | q
      · cases q
        cases equiv
        exact Or.inr (Or.inl ⟨rfl,⟨s₀,HEq.rfl⟩⟩)
      · cases q
      · exact Or.inr (Or.inr (by
          change (eval Powers.dark e f₀) (eval Powers.dark e s₀) = _
          rw [q]
          rfl))
  rcases q (extend observeEnd Powers.nil) rfl with ⟨q,equiv⟩ | ⟨q,equiv⟩ | q
  · cases q
    exact Or.inl ⟨rfl,equiv⟩
  · cases q
  · exact Or.inr q

theorem recognizeEnd (t : Tm [] (EndObs ⇒ Ans)) (n : Nat) :
    eval Powers.dark Powers.nil t observeEnd = some n ↔ Conv t (expected n) := by
  constructor
  · intro h
    obtain ⟨u,hu,lu,_⟩ := normal_exists t
    have h' : eval Powers.dark Powers.nil u observeEnd = some n := by
      rw [← hu.semantic Powers.dark]
      exact h
    cases lu with
    | lam lbody =>
      cases lbody with
      | base hbody =>
        cases hbody with
        | var j =>
          cases j with
          | vs j => exact nomatch j
        | con i =>
          change none = some n at h'
          cases h'
        | @app Γ₀ a₀ b₀ f s hf hs =>
          change eval Powers.dark (extend observeEnd Powers.nil)
            (.app f s) = some n at h'
          rcases head_ans f hf with ⟨q,equiv⟩ | q
          · cases q
            cases equiv
            have hsconv : Conv s (Powers.numeral (Γ := [EndObs]) n) := by
              apply by_eval
              intro e
              funext f x
              erw [Powers.eval_numeral]
              have rel := measuresEnd_term s (extend observeEnd Powers.nil) e
                (f := f) (x := x) (fun j => by
                  cases j with
                  | vz => exact observer_related f x (e .vz)
                  | vs j => exact nomatch j)
              have relU := rel Powers.up f (unary_related f x)
              have relO := relU (some 0) x (endpoint_related f x)
              have hn : eval Powers.dark (extend observeEnd Powers.nil) s
                    Powers.up (some 0) = some n := by
                exact h'
              exact relO n hn
            exact hu.trans (by
              unfold expected
              exact .lam (.app (.refl _) hsconv))
          · change (eval Powers.dark (extend observeEnd Powers.nil) f)
              (eval Powers.dark (extend observeEnd Powers.nil) s) = some n at h'
            rw [q] at h'
            cases h'
  · intro h
    rw [h.semantic Powers.dark]
    have eexp : eval Powers.dark Powers.nil (expected n) observeEnd =
        eval Powers.dark (extend observeEnd Powers.nil) (Powers.numeral n)
          Powers.up (some 0) := by
      rfl
    rw [eexp]
    rw [Powers.eval_numeral]
    have hp : Powers.power Powers.up n (some 0) = some n := by
      simpa [Powers.observe, Powers.eval_numeral] using Powers.numeral_read n
    exact hp

end Matching.Adversary.Arena

/-! A single equation. All probes apply the same unknown at a
fixed type. The two sides are built without any rigid constants. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

abbrev Target := EndObs ⇒ Ans
abbrev Unknown (d : Nat) := Goal (Box d)

def call (B : Board (Fin d)) (P : Palette (Fin d))
    (r : Row (Fin d) 1) (x : Tm Γ (Unknown d)) : Tm Γ Out :=
  let w := r.mode
  let g := r.slots none
  .app (.app (.app (.app (.app x (tokenTm w (r.slots (some 0)))) (haltTm B w))
    (actionTm B P w g (.put true))) (actionTm B P w g (.put false))) (actionTm B P w g .get)

def testBody (B : Board (Fin d)) (P : Palette (Fin d)) (i : Trial (Fin d)) :
    Tm [] (Unknown d ⇒ Target) :=
  .lam (.lam (.app (call B P i.row (.var (.vs .vz))) (.lam
    (.app (.var (.vs .vz)) (.app (.var .vz) (numeral i.input.num))))))

def leftTest (B : Board (Fin d)) (P : Palette (Fin d)) (i : Trial (Fin d)) :
    Tm [Unknown d] Target := .app (sub empty (testBody B P i)) (.var .vz)

def rightTest (i : Trial (Fin d)) : Tm [] Target := expected i.goal.num

def equation (B : Board (Fin d)) (P : Palette (Fin d)) : Problem :=
  ⟨[Unknown d],Bundle Target,bundle (leftTest B P) (trials B P),bundle rightTest (trials B P)⟩

def instanceOf (M : Queue.Machine m) : Problem := equation (board M) (canonical (m+6))

theorem eval_call (B : Board (Fin d)) (P : Palette (Fin d))
    (r : Row (Fin d) 1) (x : Tm Γ (Unknown d)) (e : Assignment Counts Γ) :
    eval dark e (call B P r x) = execute (engine B P) (eval dark e x) r := by
  let g := r.slots none
  let w := r.mode
  change eval dark e x (eval dark e (tokenTm w (r.slots (some 0))))
    (eval dark e (haltTm B w)) (eval dark e (actionTm B P w g (.put true)))
    (eval dark e (actionTm B P w g (.put false))) (eval dark e (actionTm B P w g .get)) = _
  erw [eval_token,eval_halt e B w g,eval_action,eval_action,eval_action]
  rfl

theorem eval_probe (B : Board (Fin d)) (P : Palette (Fin d))
    (i : Trial (Fin d)) (z : Tm [] (Unknown d)) :
    eval dark nil (.app (testBody B P i) z) observeEnd =
    execute (engine B P) (eval dark nil z) i.row (readAt i.input) := by
  let e : Assignment Counts [EndObs,Unknown d] :=
    extend observeEnd (extend (eval dark nil z) nil)
  apply congr (eval_call B P i.row (.var (.vs .vz)) e)
  funext y
  exact congrArg (fun v => observeEnd (y v))
    (eval_n (extend (a := A) y e) i.input.num)

theorem test_sub (B : Board (Fin d)) (P : Palette (Fin d)) (i)
    (σ : Sub [Unknown d] []) :
    sub σ (leftTest B P i) = .app (testBody B P i) (σ .vz) := by
  rw [leftTest,sub,Powers.closed_sub]
  rfl

end Matching.Adversary.Arena.Code

/-! Reduce the queue problem to ordinary positive matching.
Both endpoints quantify over all terms permitted by the repository. -/
namespace Matching.Adversary.Arena.Code

open Probe Paths
open Probe.Level (one two big)
open Powers (Model count dark nil)
open Trim (C U A o)
variable {D X Y : Type} {d n m : Nat}
open Powers (Counts numeral)
variable {Γ Δ : Ctx} {a b : Ty}
variable {B : Board (Fin d)} {P : Palette (Fin d)} {z : Tm [] (Goal (Box d))}
  {v : Results d 1} {f : Wires (Fin d) 1}

theorem test_iff (B : Board (Fin d)) (P : Palette (Fin d))
    (σ : Sub [Unknown d] []) (i) :
    Conv (sub σ (leftTest B P i)) (rightTest i) ↔
    execute (engine B P) (eval dark nil (σ .vz)) i.row (readAt i.input) = some i.goal.num := by
  rw [test_sub,rightTest,← recognizeEnd,eval_probe]

theorem solve_iff (B : Board (Fin d)) (P : Palette (Fin d))
    (σ : Sub [Unknown d] []) :
    Solves (equation B P) σ ↔ Accepted B P (σ .vz) := by
  change Conv (sub σ (bundle (leftTest B P) (trials B P))) (bundle rightTest (trials B P)) ↔ _
  rw [sub_bundle,bundle_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => test_iff B P σ _

theorem board_equation (B : Board (Fin d)) (P : Palette (Fin d)) :
    common B ↔ Solvable (equation B P) := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨push (witness _ p) empty,(solve_iff _ _ _).mpr (win_accepted p h)⟩
  · rintro ⟨σ,h⟩
    exact accept_win (extract_control (valid B P) _) ((solve_iff B P σ).mp h)

theorem reduction (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ Solvable (instanceOf M) :=
  (board_iff M).trans (board_equation (board M) (canonical (m+6)))

theorem open_reduction (M : Queue.Machine m) :
    Queue.acceptsQueue M ↔ OpenSolvable (instanceOf M) :=
  (reduction M).trans (Matching.open_iff _).symm

end Matching.Adversary.Arena.Code
