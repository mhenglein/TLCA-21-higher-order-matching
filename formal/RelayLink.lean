import RelayExpand

/-! Interpret an erased term in a model building plans. Compare
with any constant ground carrier interpreting the callback. When
the plan binds a variable its ground assignment can be extended. -/
namespace Matching.Relay

open Profile (Callback)

abbrev Script := Nat → Plan
abbrev Scripts := Const Script
abbrev dead : Script := fun _ => .dead

def zero {α : Type} (b : α) : (a : Ty) → Val (Const α) a
  | .atom _ => b
  | .arr _ a => fun _ => zero b a

def erased {α : Type} (b : α) : Constants (Const α) := fun a _ => zero b a
def outside {α : Type} (b : α) {Γ : Ctx} : Assignment (Const α) Γ :=
  fun {a} _ => zero b a

structure World (α : Type) where
  d : Nat
  e : Nat → α

variable {α : Type} {i k : Nat}

def After (r s : World α) := r.d ≤ s.d ∧ ∀ j, j < r.d → s.e j = r.e j

theorem stay (r : World α) : After r r := ⟨Nat.le_refl _,fun _ _ => rfl⟩

theorem After.trans {r s t : World α} (p : After r s) (q : After s t) : After r t :=
  ⟨Nat.le_trans p.1 q.1, fun j l => (q.2 _ (Nat.lt_of_lt_of_le l p.1)).trans (p.2 j l)⟩

def grow (s : World α) (x : α) : World α := ⟨s.d+1,put s.e s.d x⟩

theorem grows (s : World α) (x : α) : After s (grow s x) :=
  ⟨Nat.le_succ _,fun _ h => ite_eq_right (Nat.ne_of_lt h)⟩

def Link (i k : Nat) (b : α) (w : Val (Const α) (Callback i k)) :
    (a : Ty) → World α → Val Scripts a → Val (Const α) a → Prop
  | .atom _, r, t, y => ∀ s, After r s → ∀ l, play i k (fun _ => w) b (t s.d) l s.d s.e = y
  | .arr a c, r, f, g => ∀ s, After r s → ∀ x y, Link i k b w a s x y →
      Link i k b w c s (f x) (g y)

variable {b : α} {w : Val (Const α) (Callback i k)} {a : Ty} {r s : World α}

theorem later {t : Val Scripts a} {u : Val (Const α) a}
    (l : Link i k b w a r t u) (p : After r s) : Link i k b w a s t u := by
  cases a <;> exact fun z q => l _ (p.trans q)

theorem key (s : World α) (x : α) :
    Link i k b w (.atom i) (grow s x) (fun _ => .param s.d) x := by
  intro u p _
  exact (p.2 s.d (Nat.lt_succ_self _)).trans (ite_eq_left rfl)

theorem zero_link (a : Ty) (r : World α) :
    Link i k b w a r (zero dead a) (zero b a) := by
  induction a generalizing r with
  | atom => exact fun _ _ _ => rfl
  | arr _ _ _ ih => exact fun s _ _ _ _ => ih s

theorem erased_eval {Γ : Ctx} (t : Tm Γ a) (r : World α)
    (e : Assignment Scripts Γ) (f : Assignment (Const α) Γ)
    (p : ∀ {u} (x : Var Γ u), Link i k b w u r (e x) (f x)) :
    Link i k b w a r (eval (erased dead) e t) (eval (erased b) f t) := by
  induction t generalizing r with
  | var x => exact p x
  | con _ => exact zero_link _ _
  | app _ _ l h =>
    have z := l r e f p
    rw [Link] at z
    exact z _ (stay r) _ _ (h r e f p)
  | lam t ih =>
    intro s h x y q
    apply ih s (extend x e) (extend y f)
    intro _ j
    cases j with
    | vz => exact q
    | vs j => exact later (p j) h

end Matching.Relay
