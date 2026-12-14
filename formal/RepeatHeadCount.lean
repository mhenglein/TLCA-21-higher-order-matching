import RepeatHeadGuard

/-! Count an application of a unary endomorphism variable once if the
argument of an earlier application of that very binder contains it.
The earlier application may be arbitrarily far away. -/
namespace Matching.RepeatHead

open Star (U)

abbrev Seen (Γ : Ctx) := ∀ {i}, Var Γ (U i) → Bool

def fresh (s : Seen Γ) : {a : Ty} → Seen (a :: Γ)
  | _, _, .vz => false
  | _, _, .vs x => s x

def note (s : Seen Γ) (x : Var Γ (U i)) : Seen Γ :=
  fun {j} y => if i = j ∧ x.level = y.level then true else s y

inductive View {Γ : Ctx} : {a b : Ty} → Tm Γ (a ⇒ b) → Type
  | plain (f : Tm Γ (a ⇒ b)) : View f
  | single (x : Var Γ (U i)) : View (.var x)

def view {Γ : Ctx} : {a b : Ty} → (f : Tm Γ (a ⇒ b)) → View f
  | .atom i, .atom j, .var x =>
    if e : i = j then by subst j; exact .single x else .plain _
  | _, _, f => .plain f

def inside {Γ : Ctx} {a b : Ty} {f : Tm Γ (a ⇒ b)} (z : View f)
    (l r : Seen Γ → Nat) (s : Seen Γ) : Nat :=
  match z with
  | .plain _ => l s + r s
  | .single x => if s x then 1 + r s else r (note s x)

def tally : {Γ : Ctx} → {a : Ty} → Tm Γ a → Seen Γ → Nat
  | _, _, .var _, _ | _, _, .con _, _ => 0
  | _, _, .lam t, s => tally t (fresh s)
  | _, _, .app f x, s => inside (view f) (tally f) (tally x) s

def clear : Seen Γ := fun _ => false
def count (t : Tm Γ a) := tally t clear

theorem unary (x : Var Γ (U i)) (t : Tm Γ (.atom i)) (s : Seen Γ) :
    tally (.app (.var x) t) s = if s x then 1 + tally t s else tally t (note s x) := by
  simp [tally,view,inside]

end Matching.RepeatHead
