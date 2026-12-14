import AdvProtocol
import AdvCounter
import Neutral

/-! A fresh observer at the answer atom recognizes exactly the Church
numeral supplied to it. The auxiliary relation counts only at the data
atom. It imposes no conditions at other atoms. -/
namespace Matching.Adversary.Arena

open Trim
open Matching
open Matching.Exposure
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
    have hu0 := (Exposure.correct t).1
    have lu0 := (Exposure.correct t).2
    generalize q : Exposure.normal t = u at hu0 lu0
    have hu := hu0
    have lu := lu0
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
