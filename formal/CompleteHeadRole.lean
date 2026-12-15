import CompleteHeadSafe

/-! Read a normalized left side. A variable can be rigid under
readback, an ordinary variable, or an unknown with a plan. -/
namespace Matching.CompleteHead
open Visibility

inductive Kind (a : Ty) where
  | rigid
  | localVar
  | unknown (p : Plan a)

abbrev Kinds (Γ : Ctx) := ∀ {a}, Var Γ a → Kind a

variable {Γ : Ctx} {a b : Ty} {q : Bool} {v : Family a} {r : Kinds Γ} {e : Envs Γ}

def neutral : Kind a → Bool
  | .rigid => true
  | _ => false

def inner : Bool → Kind a
  | true => .rigid
  | false => .localVar

def moreKinds (r : Kinds Γ) (q : Bool) : Kinds (a :: Γ)
  | _, .vz => inner q
  | _, .vs i => r i

def rest : Kind (a ⇒ b) → Kind b
  | .unknown p => .unknown p.2
  | .rigid => .rigid
  | .localVar => .localVar

def slot : Kind (a ⇒ b) → Slot a
  | .unknown p => p.1
  | _ => none

def kind : {Γ : Ctx} → {a : Ty} → Kinds Γ → Tm Γ a → Kind a
  | _, _, r, .var x => r x
  | _, _, _, .con _ => .rigid
  | _, _, r, .app f _ => rest (kind r f)
  | _, _, _, .lam _ => .localVar

def Grant : Kind a → Family a → Prop
  | .rigid, v => Bare a v
  | .localVar, v => Safe a v
  | .unknown p, v => Permits a p v

def Given (r : Kinds Γ) (e : Envs Γ) :=
  ∀ {a} (x : Var Γ a), Grant (r x) (fun j => e j x)

theorem given_more (h : Given r e) (g : Realized q a v) :
    Given (moreKinds r q) (fun j => extend (v j) (e j)) := by
  intro _ i
  cases i with
  | vs x => exact h x
  | vz => cases q <;> exact g

theorem grant_base {i : Nat} {k : Kind (.atom i)} {w : Family (.atom i)} (g : Grant k w)
    (q : Bool) : Requested q (.atom i) w := by
  have h : Safe (.atom i) w := by
    cases k with
    | rigid => exact (safe_reads_bare _).2 _ g
    | localVar | unknown => exact g
  cases q <;> exact h

theorem request_lam {f : Family (a ⇒ b)}
    (h : ∀ x : Family a, Realized q a x → Requested q b (fun j => f j (x j))) :
    Requested q (a ⇒ b) f := by
  cases q with
  | false =>
    change Safe (a ⇒ b) f
    rw [Safe]
    exact h
  | true =>
    intro n
    obtain ⟨l,d,r⟩ := h _ (bare_var a n) (n+1)
    exact ⟨l,d,fun k hk => congrArg Code.lam (r k hk)⟩

def altered (v : Family a) (n : Nat) (u : Obj a) : Family a :=
  fun j => if j = some n then u else v j

/-- A rigid head can fund a single arbitrary exception, including
at a function type. Its arguments are allowed to vary. -/
theorem exception (h : Bare a v) (n : Nat) (u : Obj a) : Safe a (altered v n u) := by
  induction a with
  | atom =>
    exact cut_head n h (fun _ ne => ite_eq_right ne)
  | arr a b _ ih =>
    rw [Safe]
    intro x g
    have step := ih (bare_app h ((safe_reads_bare a).1 _ g)) (u (x (some n)))
    have eq : (fun j => altered v n u j (x j)) =
        altered (a := b) (fun j => v j (x j)) n (u (x (some n))) := by
      funext j
      unfold altered
      split
      · next e => rw [e]
      · rfl
    rw [eq]
    exact step

end Matching.CompleteHead
