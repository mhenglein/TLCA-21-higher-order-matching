import ProfileRelay
import Fourth

/-! Attach a possible replacement just to the leading parameters
of a closed answer. Number the arguments of nested calls by depth.
The same mask applies throughout an answer. -/
namespace Matching.Profile

open CallCode

inductive Action : Ty → Type
  | keep {a : Ty} : Action a
  | drop (i k : Nat) : Action (Relay i k)

abbrev Labels (Γ : Ctx) := ∀ {a}, Var Γ a → Action a
abbrev Scheme := ∀ a, Action a
abbrev initial : Labels [] := fun j => nomatch j

variable {Γ : Ctx} {a : Ty} {F : Frame} {D : Closed}

def add (p : Labels Γ) (w : Action a) : Labels (a :: Γ)
  | _, .vz => w
  | _, .vs j => p j

def emit (m : Mask) (d : Nat) : {a : Ty} → Action a → Var Γ a → Tm Γ a
  | _, .keep, j => .var j
  | _, .drop i k, j => if m d then .var j else defaultRelay i k

def change (m : Mask) : {Γ : Ctx} → {a : Ty} → Labels Γ → Nat → Tm Γ a → Tm Γ a
  | _, _, p, d, .var j => emit m d (p j) j
  | _, _, _, _, .con i => .con i
  | _, _, p, d, .app f t => .app (change m p d f) (change m p (d+1) t)
  | _, _, p, d, .lam t => .lam (change m (add p .keep) d t)

def prepare (A : Scheme) (m : Mask) : {Γ : Ctx} → {a : Ty} → Labels Γ → Tm Γ a → Tm Γ a
  | _, a ⇒ _, p, .lam t => .lam (prepare A m (add p (A a)) t)
  | _, _, p, .var x => change m p 0 (.var x)
  | _, _, p, .con n => change m p 0 (.con n)
  | _, _, p, .app f x => change m p 0 (.app f x)

def trim (A : Scheme) (m : Mask) (t : Tm [] a) := prepare A m initial t

theorem keep_all (p : Labels Γ) (d : Nat) (t : Tm Γ a) : change full p d t = t := by
  induction t generalizing d with
  | var j => rw [change]; cases p j <;> rfl
  | con => rfl
  | app _ _ l r => rw [change,l,r]
  | lam _ ih => rw [change,ih]

theorem original (A : Scheme) (p : Labels Γ) (t : Tm Γ a) : prepare A full p t = t := by
  induction t with
  | lam _ ih => rw [prepare,ih]
  | var | app | con => rw [prepare,keep_all]

def Permitted (D : Closed) : {a : Ty} → Action a → Prop
  | _, .keep => True
  | _, .drop i _ => Low D i

def Aligned (D : Closed) (F : Frame) (p : Labels Γ) (e : Envs F Γ) :=
  ∀ {a} (x : Var Γ a) (d : Nat), Safe D F a (fun m => eval F.interp (e m) (emit m d (p x) x))

theorem static (e : Assignment F.Base Γ) (r : In F e) (p : Labels Γ)
    (w : ∀ {a} (x : Var Γ a), Permitted D (p x)) : Aligned D F p (fun _ => e) := by
  intro a x d
  dsimp only
  have allowed := w x
  cases z : p x with
  | keep => exact stable (r x) D
  | drop i k =>
    rw [z] at allowed
    have h : (fun m => eval F.interp e (emit m d (.drop i k) x)) =
        swap d (e x) (fill F i k) := by
      funext m
      cases a : m d <;> simp [emit,a,swap,defaults,eval] <;> rfl
    rw [h]
    exact switched (r x) (replaces allowed F k) d

theorem dynamic {e : Envs F Γ} {p : Labels Γ} (z : Aligned D F p e)
    {v : Family F a} (h : Safe D F a v) :
    Aligned D F (add p (.keep (a := a))) (fun m => extend (v m) (e m)) := by
  intro _ x d
  cases x with
  | vz => exact h
  | vs j =>
    have eq (m : Mask) :
        eval F.interp (extend (v m) (e m)) (emit m d (p j) (.vs j)) =
        eval F.interp (e m) (emit m d (p j) j) := by
      cases p j with
      | keep => rfl
      | drop i k =>
        cases b : m d <;> simp [emit,b,defaults,eval,extend] <;> rfl
    simp only [add,eq]
    exact z j d

theorem changes (t : Tm Γ a) (d : Nat) (e : Envs F Γ)
    (r : ∀ m, In F (e m)) (p : Labels Γ) (z : Aligned D F p e) :
    Safe D F a (fun m => eval F.interp (e m) (change m p d t)) := by
  induction t generalizing d with
  | var i => exact z i d
  | con _ => exact safe_tag _ _ _ _
  | app f x l k =>
    have h := l d e r p z
    rw [Safe] at h
    exact h _ (fun m => .term printed (change m p (d+1) x) _ (r m)) (k _ e r p z)
  | lam t ih =>
    intro v hv h
    exact ih _ _ (fun m => cons (r m) (hv m)) _ (dynamic z h)

end Matching.Profile
