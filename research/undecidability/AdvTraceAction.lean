import AdvTraceShape

/-! Every term with switched inputs produces a finite trace in the
word language. Letters can include arbitrary higher-order probes
once specialized to unary functions. -/
namespace Matching.Adversary.Trace

open Trim
open Switch (E)
open Powers (dark nil)
variable {J : Type} {Γ : Ctx}

def choose (j : J) (s : Bits J) : Tm [] A := if s j then E else N

def step (j : J) (p : Family J C) (f : Family J U) : Family J U :=
  fun s e t => eval dark nil (choose j s) (p s e t) (f s e t)

theorem step_eq (j : J) (p : Family J C) (f : Family J U) (s : Bits J) (e : Ops)
    (t : Tape) (x : Base) :
    step j p f s e t x =
      let h := fun y => f s e t (p s e t id y)
      if s j then p s e t h x else p s e t (fun _ => h x) x := by
  unfold step choose
  cases s j <;> rfl

theorem unchanged {p : Family J C} {f : Family J U}
    (hp : Good C p) (hf : Good U f) (j : J) (h : Erases p ∨ Silent f) :
    Good U (step j p f) := by
  have a : step j p f = fun s e t => eval dark nil E (p s e t) (f s e t) := by
    funext s e t x
    apply (step_eq j p f s e t x).trans
    dsimp only
    split
    · rfl
    · change p s e t _ x = p s e t (fun y => f s e t (p s e t id y)) x
      congr 2
      funext y
      rcases h with h|h
      · exact congrArg (f s e t) (h _ _ _ _ _)
      · exact h _ _ _ _ _
  rw [a]
  exact ((closed E).app hp).app hf

theorem switched {p : Family J C} {f : Family J U}
    (hp : Good C p) (hf : Good U f) (j : J) : Good U (step j p f) := by
  rcases church hp with k|⟨w,r,a⟩
  · exact unchanged hp hf _ (Or.inl k)
  rcases unary hf with k|⟨u,d,b⟩
  · exact unchanged hp hf _ (Or.inr k)
  obtain ⟨v,l,c⟩ := splice r d j
  have h : step j p f = fun s e _ => emit s e v := by
    funext s e t x
    apply (step_eq j p f s e t x).trans
    dsimp only
    have z : p s e t = use w s e := funext (a s e t)
    simp only [z,b]
    exact c s e x
  rw [h]
  exact shift l

theorem switch_good (j : J) : Good A (fun s _ _ => eval dark nil (choose j s)) :=
  fun _ _ _ a ρ τ _ b => switched (a.rename ρ τ) b j

def Supply (σ : Bits J → Sub Γ []) :=
  ∀ {a} (i : Var Γ a), Good a (fun s _ _ => eval dark nil (σ s i))

theorem word_form (σ : Bits J → Sub Γ []) (h : Supply σ) (v : Tm Γ C) :
    ∃ w, Fine w ∧ ∃ i, ∀ s e t, eval dark nil (sub (σ s) v) (e 0) (t 0) =
      emit s e w (endAt i t) := by
  have d := fundamental v (fun s _ _ {_} i => eval dark nil (σ s i)) h
  have g : Ground (fun s e t =>
      eval dark (fun i => eval dark nil (σ s i)) v (e 0) (t 0)) :=
    (d.app (letter 0)).app (endpoint 0)
  obtain ⟨w,i,k,a⟩ := g
  refine ⟨w,k,i,?_⟩
  intro s e t
  rw [eval_sub]
  exact a _ _ _

end Matching.Adversary.Trace
