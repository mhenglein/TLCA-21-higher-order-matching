import AdvGraphRun

/-! Uniform two-input instructions. A step binds two new registers.
One special name, separate from all registers, stands for an escape.
The truth of each test is evaluated on the same straight plan. -/
namespace Matching.Adversary.Arena

inductive Act
  | put (b : Bool)
  | get
  deriving DecidableEq, Repr

abbrev Name (n : Nat) := Option (Fin n)
abbrev Env (D : Type) (n : Nat) := Name n → D

variable {D E : Type} {n : Nat}

def change (g : D) (u : Fin n → D) : Env D n
  | none => g
  | some j => u j

def begin (g s : D) : Env D 1 := change g (fun _ => s)

def bind (u : Env D n) (p : D × D) : Env D (n+2) :=
  change (u none) (Queue.extendBy p.1 (Queue.extendBy p.2 (fun i => u (some i))))

theorem bind_first (u : Env D n) (p : D × D) : bind u p (some 0) = p.1 := rfl
theorem bind_second (u : Env D n) (p : D × D) : bind u p (some 1) = p.2 := rfl

def older : Name n → Name (n+2) := Option.map (fun i => i.succ.succ)

theorem bind_older (u : Env D n) (p : D × D) (i : Name n) : bind u p (older i) = u i := by
  cases i <;> rfl

def moveNames (f : D → E) (u : Env D n) := fun i => f (u i)

theorem bind_map (f : D → E) (u : Env D n) (p : D × D) :
    moveNames f (bind u p) = bind (moveNames f u) (f p.1,f p.2) := by
  funext i
  rcases i with _|i
  · rfl
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

structure Game (D : Type) where
  initial : D
  accept : D → Bool
  next : Act → D → D → Option (Bool → D × D)

structure Board (D : Type) where
  ghost : D
  game : Bool → Game D

inductive Plan : Nat → Type where
  | stop {n : Nat} (s : Name n) : Plan n
  | step {n : Nat} (a : Act) (s t : Name n) (w : Plan (n+2)) : Plan n

def plays (g : Game D) : {n : Nat} → Plan n → Env D n → Prop
  | _, .stop i, u => g.accept (u i) = true
  | _, .step a i j w, u => ∃ f, g.next a (u i) (u j) = some f ∧
      ∀ b, plays g w (bind u (f b))

def common (B : Board D) := ∃ p : Plan 1, ∀ i,
  plays (B.game i) p (begin B.ghost (B.game i).initial)

end Matching.Adversary.Arena
